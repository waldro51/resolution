module

public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.TaylorChartData

@[expose] public section

section ApproxConstantLift

open scoped BigOperators
open MvPowerSeries IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorChartOrder

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX

universe u

section
variable {K : Type*} [CommRing K] {σ : Type}

def HasOrderAtLeast (m : ℕ) (F : MvPowerSeries σ K) : Prop := ∀ N : σ →₀ ℕ, N.degree < m → coeff N F = 0

theorem hasOrderAtLeast_zero_left (F : MvPowerSeries σ K) : HasOrderAtLeast 0 F := fun _ h => absurd h (Nat.not_lt_zero _)

theorem hasOrderAtLeast_zero_right (m : ℕ) : HasOrderAtLeast m (0 : MvPowerSeries σ K) := fun N _ => by rw [map_zero]

theorem hasOrderAtLeast_add {m : ℕ} {F G : MvPowerSeries σ K} (hF : HasOrderAtLeast m F) (hG : HasOrderAtLeast m G) : HasOrderAtLeast m (F + G) :=
  fun N h => by rw [map_add, hF N h, hG N h, add_zero]

theorem hasOrderAtLeast_mul {a b : ℕ} {F G : MvPowerSeries σ K} (hF : HasOrderAtLeast a F) (hG : HasOrderAtLeast b G) : HasOrderAtLeast (a + b) (F * G) := by
  intro N hN
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hdeg : x.1.degree + x.2.degree = N.degree := by rw [← hx, map_add]
  by_cases h1 : x.1.degree < a
  · rw [hF _ h1, zero_mul]
  · rw [hG _ (by omega), mul_zero]

theorem hasOrderAtLeast_pow {a : ℕ} {F : MvPowerSeries σ K} (hF : HasOrderAtLeast a F) : ∀ n : ℕ, HasOrderAtLeast (n * a) (F ^ n)
  | 0 => by rw [Nat.zero_mul]; exact hasOrderAtLeast_zero_left _
  | n + 1 => by rw [pow_succ, Nat.succ_mul]; exact hasOrderAtLeast_mul (hasOrderAtLeast_pow hF n) hF

end

namespace TaylorChartData
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (Q : TaylorChartData k K)

noncomputable def taylorKillW : K →+* MvPowerSeries Q.TaylorVar K := (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.zeroVarsRingHom (fun i => Q.isWVar i = true)).comp Q.τ.toRingHom

theorem coeff_taylorKillW (f : K) (N : Q.TaylorVar →₀ ℕ) :
    coeff N (Q.taylorKillW f) = if (∀ i, Q.isWVar i = true → N i = 0) then coeff N (Q.τ f) else 0 := by
  rw [taylorKillW, RingHom.comp_apply, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeff_zeroVarsRingHom]; rfl

theorem taylorKillW_residueFieldPBasisLift (j : Fin Q.L.d) : Q.taylorKillW (Q.L.W j) = C (Q.L.W j) := by
  rw [taylorKillW, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Q.hT.2.2 j, map_add, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.zeroVarsRingHom_C, map_mul,
    Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.zeroVarsRingHom_C, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.zeroVarsRingHom_X]
  simp [isWVar]

theorem coeff_zero_taylorKillW (f : K) : coeff 0 (Q.taylorKillW f) = f := by
  have h : ∀ i, Q.isWVar i = true → (0 : Q.TaylorVar →₀ ℕ) i = 0 := fun _ _ => rfl
  rw [coeff_taylorKillW, if_pos h, coeff_zero_eq_constantCoeff_apply, Q.h0]

def IsApproxConstant (p s : ℕ) (l : K) : Prop := HasOrderAtLeast (p ^ s) (Q.taylorKillW l - C l)

theorem isApproxConstant_zero_exponent (p : ℕ) (l : K) : Q.IsApproxConstant p 0 l := by
  intro N hN
  rw [pow_zero] at hN
  have hN0 : N = 0 := (Finsupp.degree_eq_zero_iff N).1 (by omega)
  subst hN0
  rw [map_sub, coeff_zero_taylorKillW, coeff_zero_C, sub_self]

theorem isApproxConstant_of_taylorKillW_eq_C (p s : ℕ) {l : K} (h : Q.taylorKillW l = C l) : Q.IsApproxConstant p s l := by
  rw [IsApproxConstant, h, sub_self]; exact hasOrderAtLeast_zero_right _

theorem isApproxConstant_residueFieldPBasisLift (p s : ℕ) (j : Fin Q.L.d) : Q.IsApproxConstant p s (Q.L.W j) := Q.isApproxConstant_of_taylorKillW_eq_C p s (Q.taylorKillW_residueFieldPBasisLift j)

theorem isApproxConstant_one (p s : ℕ) : Q.IsApproxConstant p s 1 := Q.isApproxConstant_of_taylorKillW_eq_C p s (by rw [map_one, map_one])

theorem isApproxConstant_add {p s : ℕ} {f g : K} (hf : Q.IsApproxConstant p s f) (hg : Q.IsApproxConstant p s g) : Q.IsApproxConstant p s (f + g) := by
  have : Q.taylorKillW (f + g) - C (f + g) = (Q.taylorKillW f - C f) + (Q.taylorKillW g - C g) := by rw [map_add, map_add]; ring
  rw [IsApproxConstant, this]; exact hasOrderAtLeast_add hf hg

theorem isApproxConstant_mul {p s : ℕ} {f g : K} (hf : Q.IsApproxConstant p s f) (hg : Q.IsApproxConstant p s g) : Q.IsApproxConstant p s (f * g) := by
  have : Q.taylorKillW (f * g) - C (f * g) = (Q.taylorKillW f - C f) * Q.taylorKillW g + C f * (Q.taylorKillW g - C g) := by
    rw [map_mul, map_mul]; ring
  rw [IsApproxConstant, this]
  have h1 := hasOrderAtLeast_mul hf (hasOrderAtLeast_zero_left (Q.taylorKillW g))
  have h2 := hasOrderAtLeast_mul (hasOrderAtLeast_zero_left (C f : MvPowerSeries Q.TaylorVar K)) hg
  rw [Nat.add_zero] at h1; rw [Nat.zero_add] at h2
  exact hasOrderAtLeast_add h1 h2

theorem isApproxConstant_pow {p s : ℕ} {f : K} (hf : Q.IsApproxConstant p s f) : ∀ n : ℕ, Q.IsApproxConstant p s (f ^ n)
  | 0 => by rw [pow_zero]; exact Q.isApproxConstant_one p s
  | n + 1 => by rw [pow_succ]; exact Q.isApproxConstant_mul (isApproxConstant_pow hf n) hf

theorem isApproxConstant_sum {p s : ℕ} {ι : Type*} (t : Finset ι) (f : ι → K) (hf : ∀ i ∈ t, Q.IsApproxConstant p s (f i)) :
    Q.IsApproxConstant p s (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Q.isApproxConstant_of_taylorKillW_eq_C p s (by rw [map_zero, map_zero])
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact Q.isApproxConstant_add (hf a (Finset.mem_insert_self a t)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isApproxConstant_prod {p s : ℕ} {ι : Type*} (t : Finset ι) (f : ι → K) (hf : ∀ i ∈ t, Q.IsApproxConstant p s (f i)) :
    Q.IsApproxConstant p s (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact Q.isApproxConstant_one p s
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact Q.isApproxConstant_mul (hf a (Finset.mem_insert_self a t)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isApproxConstant_pow_char_succ (p : ℕ) [Fact p.Prime] [CharP K p] {s : ℕ} {f : K} (hf : Q.IsApproxConstant p s f) : Q.IsApproxConstant p (s + 1) (f ^ p) := by
  have : CharP (MvPowerSeries Q.TaylorVar K) p := charP_of_injective_ringHom (f := C) MvPowerSeries.C_injective p
  have : Q.taylorKillW (f ^ p) - C (f ^ p) = (Q.taylorKillW f - C f) ^ p := by rw [map_pow, map_pow, sub_pow_char]
  rw [IsApproxConstant, this, pow_succ']
  exact hasOrderAtLeast_pow hf p

theorem residueFieldPBasisLift_mem (j : Fin Q.L.d) : Q.L.W j ∈ Q.R := Q.L.res.1 j

variable [IsLocalRing Q.R]

theorem mem_maximalIdeal_iff (x : Q.R) : x ∈ maximalIdeal Q.R ↔ (x : K) ∈ Desingularization.LogRegularModels.nonUnits Q.R := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Desingularization.LogRegularModels.nonUnits, Set.mem_setOf_eq, Q.isU_iff]
  exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩

theorem exists_isApproxConstant_lift (p : ℕ) [Fact p.Prime] [CharP K p] (hp : ringExpChar K = p) :
    ∀ s : ℕ, ∀ u : Q.R, ∃ l : Q.R, u - l ∈ maximalIdeal Q.R ∧ Q.IsApproxConstant p s (l : K) := by
  have hres := Q.L.res
  rw [hp] at hres
  intro s
  induction s with
  | zero => exact fun u => ⟨u, by rw [sub_self]; exact Ideal.zero_mem _, Q.isApproxConstant_zero_exponent p _⟩
  | succ s ih =>
    intro u
    obtain ⟨c, hcR, hc⟩ := hres.2.1 u u.2
    choose lf hlf using fun β => ih ⟨c β, hcR β⟩
    let wR : (Fin Q.L.d → Fin p) → Q.R := fun β => ∏ i, (⟨Q.L.W i, Q.residueFieldPBasisLift_mem i⟩ : Q.R) ^ (β i : ℕ)
    have hwR : ∀ β, ((wR β : Q.R) : K) = ∏ i, Q.L.W i ^ (β i : ℕ) := fun β => by
      simp only [wR]; push_cast; rfl
    refine ⟨∑ β, wR β * lf β ^ p, ?_, ?_⟩
    · have h1 : u - ∑ β, wR β * (⟨c β, hcR β⟩ : Q.R) ^ p ∈ maximalIdeal Q.R := by
        rw [mem_maximalIdeal_iff]
        have : ((u - ∑ β, wR β * (⟨c β, hcR β⟩ : Q.R) ^ p : Q.R) : K) =
            (u : K) - ∑ β, (∏ i, Q.L.W i ^ (β i : ℕ)) * c β ^ p := by
          push_cast
          refine congrArg _ (Finset.sum_congr rfl fun β _ => ?_)
          rw [hwR]
        rw [this]; exact hc
      have h2 : ∀ β, wR β * (⟨c β, hcR β⟩ : Q.R) ^ p - wR β * lf β ^ p ∈ maximalIdeal Q.R := by
        intro β
        rw [← mul_sub]
        refine Ideal.mul_mem_left _ _ ?_
        obtain ⟨t, ht⟩ := sub_dvd_pow_sub_pow (⟨c β, hcR β⟩ : Q.R) (lf β) p
        rw [ht]
        exact Ideal.mul_mem_right _ _ (hlf β).1
      have : u - ∑ β, wR β * lf β ^ p = (u - ∑ β, wR β * (⟨c β, hcR β⟩ : Q.R) ^ p) +
          ∑ β, (wR β * (⟨c β, hcR β⟩ : Q.R) ^ p - wR β * lf β ^ p) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [this]
      exact Ideal.add_mem _ h1 (Ideal.sum_mem _ fun β _ => h2 β)
    · have : ((∑ β, wR β * lf β ^ p : Q.R) : K) = ∑ β, (∏ i, Q.L.W i ^ (β i : ℕ)) * ((lf β : Q.R) : K) ^ p := by
        push_cast
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [hwR]
      rw [this]
      refine Q.isApproxConstant_sum _ _ fun β _ => Q.isApproxConstant_mul (Q.isApproxConstant_prod _ _ fun i _ => Q.isApproxConstant_pow (Q.isApproxConstant_residueFieldPBasisLift p _ i) _) ?_
      exact Q.isApproxConstant_pow_char_succ p (hlf β).2

end TaylorChartData
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorChartOrder

end ApproxConstantLift

section HasseSystem

open scoped BigOperators
open MvPowerSeries IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorChartOrder

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX

universe u

namespace TaylorChartData
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (Q : TaylorChartData k K)

def embedExponent (b : Fin Q.L.r → ℤ) : Q.TaylorVar → ℤ := Sum.elim b (fun _ => 0)

theorem embedExponent_add (a b : Fin Q.L.r → ℤ) : Q.embedExponent (a + b) = Q.embedExponent a + Q.embedExponent b := by
  funext i; rcases i with i | i <;> simp [embedExponent]

theorem isValidExponent_embedExponent {b : Fin Q.L.r → ℤ} (hb : b ∈ Q.L.Q) : Q.IsValidExponent (Q.embedExponent b) :=
  ⟨by simpa [embedExponent] using hb, fun _ => by simp [embedExponent], fun _ => by simp [embedExponent]⟩

theorem laurentMonomial_embedExponent (b : Fin Q.L.r → ℤ) : Q.laurentMonomial (Q.embedExponent b) = Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial Q.L.e b := by
  rw [laurentMonomial_eq_mul_prod_parameters]; simp [embedExponent]

theorem laurentMonomial_single_eq_parameters (j : Fin Q.L.c) : Q.laurentMonomial (Pi.single (Sum.inr (Sum.inl j)) 1) = Q.L.y j := by
  rw [laurentMonomial, Finset.prod_eq_single (Sum.inr (Sum.inl j))]
  · simp [coordUnit]
  · intro b _ hb; rw [Pi.single_eq_of_ne hb, zpow_zero]
  · simp

variable [IsLocalRing Q.R]

theorem maximalIdeal_eq_span_monomial : maximalIdeal Q.R = Ideal.span {x | ∃ p, Q.IsValidExponent p ∧ p ≠ 0 ∧ x = Q.monomial p} := by
  apply le_antisymm
  · intro x hx
    rw [mem_maximalIdeal_iff, Q.L.maxl] at hx
    have key : ∀ z ∈ Submodule.span Q.R ({f | ∃ a ∈ Q.L.Q, a ≠ 0 ∧ f = ((∏ i, Q.L.e i ^ a i : Kˣ) : K)} ∪
        Set.range Q.L.y), ∃ w ∈ Ideal.span {x | ∃ p, Q.IsValidExponent p ∧ p ≠ 0 ∧ x = Q.monomial p}, (w : K) = z := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨a, ha, ha0, rfl⟩ | ⟨j, rfl⟩
        · refine ⟨Q.monomial (Q.embedExponent a), Ideal.subset_span ⟨_, Q.isValidExponent_embedExponent ha, ?_, rfl⟩, ?_⟩
          · intro h; apply ha0; funext i; have := congrFun h (Sum.inl i); simpa [embedExponent] using this
          · rw [coe_monomial _ (Q.isValidExponent_embedExponent ha), laurentMonomial_embedExponent]; rfl
        · refine ⟨Q.monomial (Pi.single (Sum.inr (Sum.inl j)) 1),
            Ideal.subset_span ⟨_, Q.isValidExponent_single _ rfl, ?_, rfl⟩, ?_⟩
          · intro h; have := congrFun h (Sum.inr (Sum.inl j)); simp at this
          · rw [coe_monomial _ (Q.isValidExponent_single _ rfl), laurentMonomial_single_eq_parameters]
      | zero => exact ⟨0, Ideal.zero_mem _, rfl⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        exact ⟨a + b, Ideal.add_mem _ ha hb, rfl⟩
      | smul r x _ hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        exact ⟨r * a, Ideal.mul_mem_left _ _ ha, rfl⟩
    obtain ⟨w, hw, hwx⟩ := key _ hx
    rwa [show x = w from Subtype.ext hwx.symm]
  · rw [Ideal.span_le]
    rintro x ⟨p, hp, hp0, rfl⟩
    by_cases hb : (fun i => p (Sum.inl i)) = 0
    · have : ∃ j, p (Sum.inr (Sum.inl j)) ≠ 0 := by
        by_contra h
        push_neg at h
        apply hp0; funext i
        rcases i with a | j | j
        · exact congrFun hb a
        · exact h j
        · exact hp.2.2 j
      obtain ⟨j, hj⟩ := this
      set s : Q.TaylorVar → ℤ := Pi.single (Sum.inr (Sum.inl j)) 1 with hs
      have hv : Q.IsValidExponent (p - s) := by
        refine ⟨?_, fun j' => ?_, fun j' => ?_⟩
        · have : (fun i => (p - s) (Sum.inl i)) = fun i => p (Sum.inl i) := by funext i; simp [hs]
          rw [this]; exact hp.1
        · have h1 := hp.2.1 j'
          by_cases hjj : j' = j
          · subst hjj; have := hp.2.1 j'; simp [hs]; omega
          · simp [hs, hjj, h1]
        · simp [hs, hp.2.2 j']
      have he : p = s + (p - s) := by abel
      rw [he, Q.monomial_add (Q.isValidExponent_single _ rfl) hv]
      refine Ideal.mul_mem_right _ _ ((mem_maximalIdeal_iff Q _).2 ?_)
      rw [coe_monomial _ (Q.isValidExponent_single _ rfl), laurentMonomial_single_eq_parameters, Q.L.maxl]
      exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    · set b := fun i => p (Sum.inl i) with hbdef
      have hv : Q.IsValidExponent (p - Q.embedExponent b) := by
        refine ⟨?_, fun j' => ?_, fun j' => ?_⟩
        · have : (fun i => (p - Q.embedExponent b) (Sum.inl i)) = 0 := by funext i; simp [embedExponent, hbdef]
          rw [this]; exact Q.L.Q.zero_mem
        · simp [embedExponent, hp.2.1 j']
        · simp [embedExponent, hp.2.2 j']
      have he : p = Q.embedExponent b + (p - Q.embedExponent b) := by abel
      rw [he, Q.monomial_add (Q.isValidExponent_embedExponent hp.1) hv]
      refine Ideal.mul_mem_right _ _ ((mem_maximalIdeal_iff Q _).2 ?_)
      rw [coe_monomial _ (Q.isValidExponent_embedExponent hp.1), laurentMonomial_embedExponent]
      exact laurentMonomial_mem_nonUnits Q.L hp.1 hb

theorem exists_finset_isValidExponent_closure : ∃ G : Finset (Q.TaylorVar → ℤ), (∀ g ∈ G, Q.IsValidExponent g ∧ g ≠ 0) ∧
    ∀ p, Q.IsValidExponent p → p ∈ AddSubmonoid.closure (G : Set (Q.TaylorVar → ℤ)) := by
  classical
  obtain ⟨G0, hG0⟩ := Q.L.fg
  set G := (G0.filter (· ≠ 0)).image Q.embedExponent ∪ Finset.univ.image (fun j => (Pi.single (Sum.inr (Sum.inl j)) 1 : Q.TaylorVar → ℤ))
    with hG
  refine ⟨G, ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_union.1 hg with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨ha1, ha0⟩ := Finset.mem_filter.1 ha
      refine ⟨Q.isValidExponent_embedExponent (hG0 ▸ AddSubmonoid.subset_closure ha1), ?_⟩
      intro h0; apply ha0; funext i; have := congrFun h0 (Sum.inl i); simpa [embedExponent] using this
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h
      refine ⟨Q.isValidExponent_single _ rfl, ?_⟩
      intro h0; have := congrFun h0 (Sum.inr (Sum.inl j)); simp at this
  · intro p hp
    have hemb : ∀ b ∈ AddSubmonoid.closure (G0 : Set (Fin Q.L.r → ℤ)),
        Q.embedExponent b ∈ AddSubmonoid.closure (G : Set (Q.TaylorVar → ℤ)) := by
      intro b hb
      induction hb using AddSubmonoid.closure_induction with
      | mem g hg =>
        by_cases h0 : g = 0
        · subst h0
          have : Q.embedExponent 0 = 0 := by funext i; rcases i with i | i <;> simp [embedExponent]
          rw [this]; exact AddSubmonoid.zero_mem _
        · exact AddSubmonoid.subset_closure (Finset.mem_union_left _
            (Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨hg, h0⟩, rfl⟩))
      | zero =>
        have : Q.embedExponent 0 = 0 := by funext i; rcases i with i | i <;> simp [embedExponent]
        rw [this]; exact AddSubmonoid.zero_mem _
      | add x y _ _ hx hy => rw [embedExponent_add]; exact AddSubmonoid.add_mem _ hx hy
    have hsplit : p = Q.embedExponent (fun i => p (Sum.inl i)) +
        ∑ j, (p (Sum.inr (Sum.inl j))).toNat • (Pi.single (Sum.inr (Sum.inl j)) 1 : Q.TaylorVar → ℤ) := by
      funext i
      rcases i with a | j | j
      · simp [embedExponent]
      · simp only [Pi.add_apply, embedExponent, Sum.elim_inr, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
          Sum.inr.injEq, Sum.inl.injEq, zero_add]
        rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
        simp [Int.toNat_of_nonneg (hp.2.1 j)]
      · simp [embedExponent, hp.2.2 j]
    rw [hsplit]
    refine AddSubmonoid.add_mem _ (hemb _ (hG0 ▸ hp.1)) (AddSubmonoid.sum_mem _ fun j _ => ?_)
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))) _

noncomputable def hasseSystem : Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.HasseMonomialData (Desingularization.LogResolution.primeSubfield k) Q.R Q.TaylorVar where
  D := Q.hasseDeriv
  D_zero := Q.hasseDeriv_zero
  leib := Q.hasseDeriv_mul
  isY := Q.isYVar
  isW := Q.isWVar
  Valid := Q.IsValidExponent
  mon := Q.monomial
  valid_add _ _ hp hq := Q.isValidExponent_add hp hq
  mon_add _ _ hp hq := Q.monomial_add hp hq
  valid_zero := Q.isValidExponent_zero
  mon_zero := Q.monomial_zero
  valid_single := Q.isValidExponent_single
  delta _ N hp := Q.monomial_mul_hasseDeriv_monomial hp N
  coeff_eq_zero_of_exists_isW _ N hp hN := Q.coeffProdOneAddXZPow_eq_zero_of_isWVar hp N hN
  ylead := Q.yExponent
  ylead_spec _ hp := Q.yExponent_spec hp
  m_span := Q.maximalIdeal_eq_span_monomial
  gens := Q.exists_finset_isValidExponent_closure

theorem hasseSystem_existsApproxConstantLift (p : ℕ) [Fact p.Prime] [CharP K p] (hp : ringExpChar K = p) : Q.hasseSystem.ExistsApproxConstantLift := by
  intro n u
  obtain ⟨l, hul, hl⟩ := Q.exists_isApproxConstant_lift p hp n u
  refine ⟨l, hul, fun N hNW hN0 => ?_⟩
  by_cases hdeg : N.degree < n
  · have hD : Q.hasseDeriv N l = 0 := by
      apply Subtype.ext
      rw [coe_hasseDeriv]
      have h1 := hl N (lt_trans hdeg (Nat.lt_pow_self (Fact.out : p.Prime).one_lt))
      have hExpZeroOnWVars : ∀ i, Q.isWVar i = true → N i = 0 := hNW
      rw [map_sub, coeff_taylorKillW, if_pos hExpZeroOnWVars, coeff_C, if_neg hN0, sub_zero] at h1
      rw [ZeroMemClass.coe_zero]; exact h1
    show Q.hasseDeriv N l ∈ _
    rw [hD]; exact Ideal.zero_mem _
  · rw [show n - N.degree = 0 by omega, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top

end TaylorChartData
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorChartOrder

end HasseSystem
