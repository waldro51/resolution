module

public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
public import Desingularization.CommutativeAlgebra.FarkasWeyl
public import Mathlib.GroupTheory.Finiteness
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.TaylorMapUniqueness
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.TaylorStableIdealMonomial
public import Desingularization.LogResolution.LogChartAlgebra.NormalizedBlowupCharts
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness

@[expose] public section

section MonomialGenerators

section PBasisConstantCoeff

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PBasisConstantCoefficient

open scoped BigOperators
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing

universe u

section
variable {K : Type u} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]
variable {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K)

noncomputable def pBasisConstCoeff (hPB : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates e y W)) (f : K) : K :=
  Classical.choose (hPB f).exists 0

variable {p e y W}

theorem pBasisConstCoeff_eq_of_eq_sum (hPB : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates e y W)) {f : K}
    (cf : (Fin r ⊕ Fin c ⊕ Fin d → Fin p) → K)
    (h : f = ∑ I, (∏ i, logCoordinates e y W i ^ (I i : ℕ)) * cf I ^ p) : pBasisConstCoeff p e y W hPB f = cf 0 := by
  have := (hPB f).unique (Classical.choose_spec (hPB f).exists) h
  unfold pBasisConstCoeff; rw [this]

theorem pBasisConstCoeff_add (hPB : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates e y W)) (f g : K) :
    pBasisConstCoeff p e y W hPB (f + g) = pBasisConstCoeff p e y W hPB f + pBasisConstCoeff p e y W hPB g := by
  have hf := Classical.choose_spec (hPB f).exists
  have hg := Classical.choose_spec (hPB g).exists
  refine (pBasisConstCoeff_eq_of_eq_sum hPB (fun I => Classical.choose (hPB f).exists I + Classical.choose (hPB g).exists I) ?_).trans rfl
  conv_lhs => rw [hf, hg]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [add_pow_char, mul_add]

theorem pBasisConstCoeff_zero (hPB : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates e y W)) : pBasisConstCoeff p e y W hPB 0 = 0 := by
  have h := pBasisConstCoeff_add hPB 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h |>.symm ▸ rfl

theorem pBasisConstCoeff_neg (hPB : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates e y W)) (f : K) :
    pBasisConstCoeff p e y W hPB (-f) = -pBasisConstCoeff p e y W hPB f := by
  have h := pBasisConstCoeff_add hPB f (-f)
  rw [add_neg_cancel, pBasisConstCoeff_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem pBasisConstCoeff_pow_mul_prod (hPB : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates e y W)) (v : K) (γ : Fin r ⊕ Fin c ⊕ Fin d → Fin p) :
    pBasisConstCoeff p e y W hPB (v ^ p * ∏ i, logCoordinates e y W i ^ (γ i : ℕ)) = if γ = 0 then v else 0 := by
  classical
  rw [pBasisConstCoeff_eq_of_eq_sum hPB (fun I => if I = γ then v else 0)]
  · by_cases h : γ = 0
    · simp [h]
    · simp [h, Ne.symm h]
  · simp [ite_pow, zero_pow hp.out.ne_zero, mul_comm]

variable (p e y W)

noncomputable def generator (u : K) (a : Fin r → ℤ) (α : Fin c → ℕ) (β : Fin d → ℕ) : K :=
  u ^ p * laurentMonomial e a * (∏ j, y j ^ α j) * ∏ l, W l ^ β l

theorem emod_toNat_lt (a : ℤ) : (a % (p : ℤ)).toNat < p := by
  have h0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h1 := Int.emod_nonneg a h0
  have h2 := Int.emod_lt_of_pos a (by exact_mod_cast hp.out.pos : (0 : ℤ) < p)
  omega

def exponentResidue (a : Fin r → ℤ) (α : Fin c → ℕ) (β : Fin d → ℕ) : Fin r ⊕ Fin c ⊕ Fin d → Fin p :=
  Sum.elim (fun i => ⟨(a i % (p : ℤ)).toNat, emod_toNat_lt p (a i)⟩)
    (Sum.elim (fun j => ⟨α j % p, Nat.mod_lt _ hp.out.pos⟩) (fun l => ⟨β l % p, Nat.mod_lt _ hp.out.pos⟩))

noncomputable def pthRootPart (u : K) (a : Fin r → ℤ) (α : Fin c → ℕ) (β : Fin d → ℕ) : K :=
  u * (∏ i, (e i : K) ^ (a i / (p : ℤ))) * (∏ j, y j ^ (α j / p)) * ∏ l, W l ^ (β l / p)

theorem laurentMonomial_eq_prod (a : Fin r → ℤ) : laurentMonomial e a = ∏ i, (e i : K) ^ a i := by
  simp [laurentMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]

theorem generator_eq_pthRootPart_pow_mul (u : K) (a : Fin r → ℤ) (α : Fin c → ℕ) (β : Fin d → ℕ) :
    generator p e y W u a α β = pthRootPart p e y W u a α β ^ p * ∏ i, logCoordinates e y W i ^ (exponentResidue p a α β i : ℕ) := by
  have hE : laurentMonomial e a = (∏ i, (e i : K) ^ (a i / (p : ℤ))) ^ p * ∏ i, (e i : K) ^ (a i % (p : ℤ)).toNat := by
    rw [laurentMonomial_eq_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hne : (e i : K) ≠ 0 := (e i).ne_zero
    have h0 : (0 : ℤ) ≤ a i % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.out.ne_zero)
    rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg h0, ← zpow_mul, ← zpow_add₀ hne]
    congr 1
    have := Int.emod_add_mul_ediv (a i) (p : ℤ)
    linarith
  have hY : ∀ {m : ℕ} (z : Fin m → K) (α : Fin m → ℕ),
      ∏ j, z j ^ α j = (∏ j, z j ^ (α j / p)) ^ p * ∏ j, z j ^ (α j % p) := by
    intro m z α
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_mul, ← pow_add, Nat.div_add_mod']
  have hT : ∏ i, logCoordinates e y W i ^ (exponentResidue p a α β i : ℕ) =
      (∏ i, (e i : K) ^ (a i % (p : ℤ)).toNat) * ((∏ j, y j ^ (α j % p)) * ∏ l, W l ^ (β l % p)) := by
    simp [Fintype.prod_sum_type, logCoordinates, exponentResidue]
  rw [generator, pthRootPart, hE, hY y α, hY W β, hT]
  ring

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PBasisConstantCoefficient

end PBasisConstantCoeff

section MonomialGenerators

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.MonomialGenerators

open scoped BigOperators
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PBasisConstantCoefficient

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]
variable {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K)

def monomialGenerators (Q : AddSubmonoid (Fin r → ℤ)) (a : Fin r → ℤ) (n : ℕ) : Set K :=
  {m | ∃ b, p ^ n • b + a ∈ Q ∧ m = laurentMonomial e b}

def generatorSet (R : Subalgebra k K) (Q : AddSubmonoid (Fin r → ℤ)) : Set K :=
  {x | ∃ u ∈ R, ∃ a' ∈ Q, ∃ α β, x = generator p e y W u a' α β}

variable {p e y W}

theorem laurentMonomial_add (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial_eq_prod, Pi.add_apply]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (e i).ne_zero _ _

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {x m : K} (hx : x ∈ R) (hm : m ∈ S) :
    x * m ∈ Desingularization.LogRegularModels.spanIn R S :=
  Submodule.smul_mem (Submodule.span R S) (⟨x, hx⟩ : R) (Submodule.subset_span hm)

theorem pBasisConstCoeff_generator_mul_mem_spanIn (hPB : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates e y W)) (R : Subalgebra k K)
    (Q : AddSubmonoid (Fin r → ℤ)) (a : Fin r → ℤ) (n : ℕ) (hy : ∀ j, y j ∈ R) (hW : ∀ l, W l ∈ R)
    (u : K) (hu : u ∈ R) (a' : Fin r → ℤ) (ha' : a' ∈ Q) (α : Fin c → ℕ) (β : Fin d → ℕ) (b : Fin r → ℤ)
    (hb : p ^ n • b + a ∈ Q) :
    pBasisConstCoeff p e y W hPB (generator p e y W u a' α β * laurentMonomial e b) ∈ Desingularization.LogRegularModels.spanIn R (monomialGenerators p e Q a (n + 1)) := by
  classical
  have h1 : generator p e y W u a' α β * laurentMonomial e b = generator p e y W u (a' + b) α β := by
    simp only [generator, laurentMonomial_add]; ring
  rw [h1, generator_eq_pthRootPart_pow_mul, pBasisConstCoeff_pow_mul_prod]
  split_ifs with hγ
  · have hdiv : ∀ i, a' i + b i = p * ((a' i + b i) / p) := fun i => by
      have h1 := congrArg Fin.val (congrFun hγ (Sum.inl i))
      simp only [exponentResidue, Sum.elim_inl, Pi.add_apply, Pi.zero_apply] at h1
      have h0 : (0 : ℤ) ≤ (a' i + b i) % p := Int.emod_nonneg _ (by exact_mod_cast hp.out.ne_zero)
      have h2 : (a' i + b i) % p = 0 := by
        have h3 : ((0 : Fin p) : ℕ) = 0 := rfl
        omega
      have := Int.emod_add_mul_ediv (a' i + b i) p
      linarith
    have hv : pthRootPart p e y W u (a' + b) α β =
        (u * (∏ j, y j ^ (α j / p)) * ∏ l, W l ^ (β l / p)) * laurentMonomial e (fun i => (a' i + b i) / p) := by
      rw [pthRootPart, laurentMonomial_eq_prod]; simp only [Pi.add_apply]; ring
    rw [hv]
    refine mul_mem_spanIn ?_ ⟨fun i => (a' i + b i) / p, ?_, rfl⟩
    · exact R.mul_mem (R.mul_mem hu (Subalgebra.prod_mem _ fun j _ => R.pow_mem (hy j) _))
        (Subalgebra.prod_mem _ fun l _ => R.pow_mem (hW l) _)
    · have heq : p ^ (n + 1) • (fun i => (a' i + b i) / (p : ℤ)) + a = p ^ n • a' + (p ^ n • b + a) := by
        funext i
        simp only [Pi.add_apply, Pi.smul_apply]
        simp only [nsmul_eq_mul]
        have h := hdiv i
        push_cast
        rw [pow_succ]
        linear_combination (-(p : ℤ) ^ n) * h
      rw [heq]
      exact Q.add_mem (Q.nsmul_mem ha' _) hb
  · exact Submodule.zero_mem _

theorem pBasisConstCoeff_mul_mem_spanIn_of_mem_closure (hPB : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates e y W)) (R : Subalgebra k K)
    (Q : AddSubmonoid (Fin r → ℤ)) (a : Fin r → ℤ) (n : ℕ) (hy : ∀ j, y j ∈ R) (hW : ∀ l, W l ∈ R)
    (s : K) (hs : s ∈ AddSubgroup.closure (generatorSet p e y W R Q)) (b : Fin r → ℤ) (hb : p ^ n • b + a ∈ Q) :
    pBasisConstCoeff p e y W hPB (s * laurentMonomial e b) ∈ Desingularization.LogRegularModels.spanIn R (monomialGenerators p e Q a (n + 1)) := by
  induction hs using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨u, hu, a', ha', α, β, rfl⟩ := hx
    exact pBasisConstCoeff_generator_mul_mem_spanIn hPB R Q a n hy hW u hu a' ha' α β b hb
  | zero => rw [zero_mul, pBasisConstCoeff_zero]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul, pBasisConstCoeff_add]; exact Submodule.add_mem _ hx hz
  | neg x _ hx => rw [neg_mul, pBasisConstCoeff_neg]; exact Submodule.neg_mem _ hx

theorem pBasisConstCoeff_pow (hPB : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates e y W)) (x : K) : pBasisConstCoeff p e y W hPB (x ^ p) = x := by
  have h := pBasisConstCoeff_pow_mul_prod hPB x 0
  simpa using h

theorem mem_spanIn_succ_of_pow_mem_spanIn (hPB : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates e y W)) (R : Subalgebra k K)
    (Q : AddSubmonoid (Fin r → ℤ)) (a : Fin r → ℤ) (n : ℕ) (hy : ∀ j, y j ∈ R) (hW : ∀ l, W l ∈ R)
    (hG : (R : Set K) ⊆ AddSubgroup.closure (generatorSet p e y W R Q)) (x : K)
    (hx : x ^ p ∈ Desingularization.LogRegularModels.spanIn R (monomialGenerators p e Q a n)) : x ∈ Desingularization.LogRegularModels.spanIn R (monomialGenerators p e Q a (n + 1)) := by
  have P : ∀ z ∈ Submodule.span R (monomialGenerators p e Q a n), ∀ s ∈ R,
      pBasisConstCoeff p e y W hPB (s * z) ∈ Desingularization.LogRegularModels.spanIn R (monomialGenerators p e Q a (n + 1)) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem m hm =>
      intro s hs
      obtain ⟨b, hb, rfl⟩ := hm
      exact pBasisConstCoeff_mul_mem_spanIn_of_mem_closure hPB R Q a n hy hW s (hG hs) b hb
    | zero => intro s _; rw [mul_zero, pBasisConstCoeff_zero]; exact Submodule.zero_mem _
    | add z w _ _ hz hw => intro s hs; rw [mul_add, pBasisConstCoeff_add]; exact Submodule.add_mem _ (hz s hs) (hw s hs)
    | smul t z _ hz =>
      intro s hs
      rw [Subalgebra.smul_def, smul_eq_mul, ← mul_assoc]
      exact hz _ (R.mul_mem hs t.2)
  have := P _ hx 1 R.one_mem
  rwa [one_mul, pBasisConstCoeff_pow] at this

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.MonomialGenerators

end MonomialGenerators

end MonomialGenerators

section IntegerPairingSaturation

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.SaturatedMonoidPairing

open scoped BigOperators

def intDot {r : ℕ} (s x : Fin r → ℤ) : ℤ := ∑ l, s l * x l

def ratPairing {r : ℕ} (x : Fin r → ℤ) : (Fin r → ℚ) →ₗ[ℚ] ℚ where
  toFun v := ∑ l, v l * (x l : ℚ)
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum, mul_assoc]

theorem ratPairing_apply {r : ℕ} (x : Fin r → ℤ) (v : Fin r → ℚ) : ratPairing x v = ∑ l, v l * (x l : ℚ) := rfl

theorem ratPairing_intCast {r : ℕ} (x s : Fin r → ℤ) : ratPairing x (fun l => (s l : ℚ)) = ((intDot s x : ℤ) : ℚ) := by
  simp [ratPairing_apply, intDot]

theorem intDot_add {r : ℕ} (s x y : Fin r → ℤ) : intDot s (x + y) = intDot s x + intDot s y := by
  simp [intDot, mul_add, Finset.sum_add_distrib]

theorem intDot_nsmul {r : ℕ} (s x : Fin r → ℤ) (q : ℕ) : intDot s (q • x) = q * intDot s x := by
  simp [intDot, Finset.mul_sum, mul_left_comm]

theorem intDot_nonneg_of_mem {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {T : Set (Fin r → ℤ)}
    (hT : AddSubmonoid.closure T = Q) {s : Fin r → ℤ} (hs : ∀ g ∈ T, 0 ≤ intDot s g) {x : Fin r → ℤ}
    (hx : x ∈ Q) : 0 ≤ intDot s x := by
  rw [← hT] at hx
  induction hx using AddSubmonoid.closure_induction with
  | mem g hg => exact hs g hg
  | zero => simp [intDot]
  | add x y _ _ hx hy => rw [intDot_add]; exact add_nonneg hx hy

theorem mem_of_intDot_nonneg_of_saturated {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ))
    (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) {m : ℕ} (g : Fin m → (Fin r → ℤ)) (hg : ∀ j, g j ∈ Q)
    (S : Finset (Fin r → ℤ))
    (hW : ∀ v : Fin r → ℚ, (∀ j, 0 ≤ ratPairing (g j) v) →
      ∃ c : (Fin r → ℤ) → ℚ, (∀ s, 0 ≤ c s) ∧ v = ∑ s ∈ S, c s • (fun l => (s l : ℚ)))
    (x : Fin r → ℤ) (hx : ∀ s ∈ S, 0 ≤ intDot s x) : x ∈ Q := by
  classical
  obtain ⟨c, hc0, hc⟩ := Desingularization.CommutativeAlgebraAndCones.RationalCones.farkasLemma r m (fun j => ratPairing (g j)) (ratPairing x) (fun v hv => by
    obtain ⟨c, hc0, hv'⟩ := hW v hv
    rw [hv', map_sum]
    refine Finset.sum_nonneg fun s hs => ?_
    rw [map_smul, smul_eq_mul, ratPairing_intCast]
    exact mul_nonneg (hc0 s) (by exact_mod_cast hx s hs))
  have hcoord : ∀ l, (x l : ℚ) = ∑ j, c j * (g j l : ℚ) := by
    intro l
    have h := LinearMap.congr_fun hc (Pi.single l 1)
    simpa [ratPairing_apply, Pi.single_apply, LinearMap.sum_apply, Finset.sum_apply] using h
  have hnat : ∀ j, ∃ n : ℕ, ((∏ i, (c i).den : ℕ) : ℚ) * c j = n := by
    intro j
    have hprod : (∏ i, (c i).den : ℕ) = (c j).den * ∏ i ∈ Finset.univ.erase j, (c i).den :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    have hz : ((∏ i, (c i).den : ℕ) : ℚ) * c j = (((c j).num * ∏ i ∈ Finset.univ.erase j, ((c i).den : ℤ) : ℤ) : ℚ) := by
      rw [hprod]; push_cast
      rw [← Rat.mul_den_eq_num]; ring
    have hnn : (0 : ℚ) ≤ ((∏ i, (c i).den : ℕ) : ℚ) * c j := mul_nonneg (Nat.cast_nonneg _) (hc0 j)
    rw [hz] at hnn ⊢
    refine ⟨((c j).num * ∏ i ∈ Finset.univ.erase j, ((c i).den : ℤ)).toNat, ?_⟩
    have h0 : (0 : ℤ) ≤ (c j).num * ∏ i ∈ Finset.univ.erase j, ((c i).den : ℤ) := by exact_mod_cast hnn
    rw [← Int.toNat_of_nonneg h0]; push_cast; rfl
  choose n hn using hnat
  have hD : 0 < ∏ i, (c i).den := Finset.prod_pos fun i _ => (c i).den_pos
  apply hsat x _ hD
  have hx' : (∏ i, (c i).den) • x = ∑ j, n j • g j := by
    funext l
    apply Int.cast_injective (α := ℚ)
    simp only [Pi.smul_apply, nsmul_eq_mul, Finset.sum_apply, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    rw [hcoord l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, hn j]
    simp [Pi.mul_apply]
  rw [hx']
  exact AddSubmonoid.sum_mem _ fun j _ => AddSubmonoid.nsmul_mem _ (hg j) _

theorem exists_bound_mem_of_nsmul_add_mem {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (hfg : Q.FG)
    (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) (a : Fin r → ℤ) :
    ∃ N : ℕ, ∀ q : ℕ, N < q → ∀ b, q • b + a ∈ Q → b ∈ Q := by
  classical
  obtain ⟨T, hT⟩ := AddSubmonoid.isAddFG_iff.mp hfg
  let g : Fin T.card → (Fin r → ℤ) := fun j => (T.equivFin.symm j).1
  have hgT : ∀ j, g j ∈ T := fun j => (T.equivFin.symm j).2
  have hTg : ∀ t ∈ T, ∃ j, g j = t := fun t ht => ⟨T.equivFin ⟨t, ht⟩, by simp [g]⟩
  obtain ⟨S, hS1, hS2⟩ := Desingularization.CommutativeAlgebraAndCones.RationalCones.weylTheorem r T.card (fun j => ratPairing (g j))
  have hDotNonneg : ∀ s ∈ S, ∀ y ∈ Q, 0 ≤ intDot s y := fun s hs y hy =>
    intDot_nonneg_of_mem hT (fun t ht => by
      obtain ⟨j, rfl⟩ := hTg t (by exact_mod_cast ht)
      have h := hS1 s hs j
      rw [ratPairing_intCast] at h
      exact_mod_cast h) hy
  refine ⟨∑ s ∈ S, (intDot s a).toNat, fun q hq b hb => ?_⟩
  refine mem_of_intDot_nonneg_of_saturated Q hsat g (fun j => hT ▸ AddSubmonoid.subset_closure (by exact_mod_cast hgT j)) S
    (fun v hv => (hS2 v).1 hv) b fun s hs => ?_
  have h1 := hDotNonneg s hs _ hb
  rw [intDot_add, intDot_nsmul] at h1
  have hsum : (intDot s a).toNat ≤ ∑ s ∈ S, (intDot s a).toNat :=
    Finset.single_le_sum (f := fun s => (intDot s a).toNat) (fun _ _ => Nat.zero_le _) hs
  have hle : intDot s a ≤ ((∑ s ∈ S, (intDot s a).toNat : ℕ) : ℤ) :=
    (Int.self_le_toNat _).trans (by exact_mod_cast hsum)
  have hq' : ((∑ s ∈ S, (intDot s a).toNat : ℕ) : ℤ) < q := by exact_mod_cast hq
  by_contra hneg
  push Not at hneg
  have : intDot s b ≤ -1 := by omega
  nlinarith

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.SaturatedMonoidPairing

end IntegerPairingSaturation

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

namespace ConductorSet

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PBasisConstantCoefficient Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.MonomialGenerators

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_ne_zero_mul_pow_mem_of_isIntegral {R : Subalgebra k K} (hfr : ∀ x : K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a / b) {f : K}
    (hf : IsIntegral R f) : ∃ c ∈ R, c ≠ 0 ∧ ∀ j : ℕ, c * f ^ j ∈ R := by
  classical
  obtain ⟨T, hT⟩ := hf.fg_adjoin_singleton
  choose a ha b hb hb0 hab using hfr
  have key : ∀ x ∈ Submodule.span R (T : Set K), (∏ t ∈ T, b t) * x ∈ R := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem t ht =>
      have e1 : t * b t = a t := (eq_div_iff (hb0 t)).1 (hab t)
      have e2 : (∏ s ∈ T, b s) * t = (∏ s ∈ T.erase t, b s) * (t * b t) := by
        rw [← Finset.mul_prod_erase T b ht]; ring
      rw [e2, e1]
      exact R.mul_mem (Subalgebra.prod_mem _ fun s _ => hb s) (ha t)
    | zero => rw [mul_zero]; exact R.zero_mem
    | add x z _ _ hx hz => rw [mul_add]; exact R.add_mem hx hz
    | smul s x _ hx => rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm]; exact R.mul_mem s.2 hx
  refine ⟨∏ t ∈ T, b t, Subalgebra.prod_mem _ fun t _ => hb t, Finset.prod_ne_zero_iff.2 fun t _ => hb0 t,
    fun j => key _ ?_⟩
  rw [hT, Subalgebra.mem_toSubmodule]
  exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton R f) j

def conductorSet (R : Subalgebra k K) (p : ℕ) (f : K) : Set K := {x | x ∈ R ∧ ∃ n : ℕ, ∀ i : ℕ, x * f ^ (p ^ n * i) ∈ R}

theorem mul_pow_prime_pow_mul_mem_of_le {R : Subalgebra k K} {p : ℕ} {f x : K} {n n' : ℕ} (hx : ∀ i : ℕ, x * f ^ (p ^ n * i) ∈ R)
    (h : n ≤ n') : ∀ i : ℕ, x * f ^ (p ^ n' * i) ∈ R := by
  intro i
  have : p ^ n' * i = p ^ n * (p ^ (n' - n) * i) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]
  rw [this]; exact hx _

theorem spanIn_conductorSet (R : Subalgebra k K) (p : ℕ) (f : K) : Desingularization.LogRegularModels.spanIn R (conductorSet R p f) = conductorSet R p f := by
  refine Set.ext fun x => ⟨fun hx => ?_, fun hx => Submodule.subset_span hx⟩
  change x ∈ Submodule.span R (conductorSet R p f) at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨R.zero_mem, 0, fun i => by rw [zero_mul]; exact R.zero_mem⟩
  | add x z _ _ hx hz =>
    obtain ⟨hxR, n1, h1⟩ := hx
    obtain ⟨hzR, n2, h2⟩ := hz
    exact ⟨R.add_mem hxR hzR, max n1 n2, fun i => by
      rw [add_mul]; exact R.add_mem (mul_pow_prime_pow_mul_mem_of_le h1 (le_max_left _ _) i) (mul_pow_prime_pow_mul_mem_of_le h2 (le_max_right _ _) i)⟩
  | smul t x _ hx =>
    obtain ⟨hxR, n1, h1⟩ := hx
    refine ⟨?_, n1, fun i => ?_⟩
    · rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem t.2 hxR
    · rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]; exact R.mul_mem t.2 (h1 i)

theorem coeff_mul_of_coeff_eq_C_of_le {σ : Type*} (F G : MvPowerSeries σ K) (cc : K) (dd : σ →₀ ℕ)
    (h : ∀ d' ≤ dd, coeff d' G = coeff d' (C cc)) : coeff dd (F * G) = coeff dd F * cc := by
  classical
  rw [← coeff_mul_C, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' : q.1 + q.2 = dd := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
  rw [h q.2 (by rw [← hq']; exact le_add_self)]

theorem coeffsIn_conductorSet_of_mem (p : ℕ) [Fact p.Prime] [CharP K p] {R : Subalgebra k K} {f : K} {σ : Type}
    (τ : K →+* MvPowerSeries σ K) (h0 : ∀ g, constantCoeff (τ g) = g) (hK : ∀ g ∈ R, CoeffsIn (R : Set K) (τ g)) :
    ∀ x ∈ conductorSet R p f, CoeffsIn (conductorSet R p f) (τ x) := by
  intro x hx dd
  obtain ⟨hxR, n, hn⟩ := hx
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  refine ⟨hK x hxR dd, max n dd.degree, fun i => ?_⟩
  have hdeg : dd.degree < p ^ max n dd.degree :=
    lt_of_lt_of_le (Nat.lt_pow_self hp1) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hpow : f ^ (p ^ max n dd.degree * i) = (f ^ i) ^ p ^ max n dd.degree := by
    rw [← pow_mul, mul_comm]
  have heq : coeff dd (τ x) * f ^ (p ^ max n dd.degree * i) = coeff dd (τ (x * f ^ (p ^ max n dd.degree * i))) := by
    rw [map_mul, hpow]
    refine (coeff_mul_of_coeff_eq_C_of_le _ _ _ _ fun d' hd' => ?_).symm
    exact PthPowerFiniteness.LowDegreeCoefficients.coeff_pow_pow_eq_coeff_C_of_degree_lt p τ h0 (f ^ i) _ d' (lt_of_le_of_lt (Finsupp.degree_mono hd') hdeg)
  rw [heq]
  exact hK _ (mul_pow_prime_pow_mul_mem_of_le hn (le_max_left _ _) i) dd

theorem subset_closure_generatorSet (p : ℕ) [Fact p.Prime] [CharP K p] (R : Subalgebra k K) {r c d : ℕ} (e : Fin r → Kˣ)
    (y : Fin c → K) (W : Fin d → K) (Q : AddSubmonoid (Fin r → ℤ))
    (hLG : (R : Set K) ⊆ Subring.closure ({x | ∃ a ∈ R, x = a ^ p} ∪ {f | ∃ a ∈ Q, f = laurentMonomial e a} ∪
      Set.range y ∪ Set.range W)) :
    (R : Set K) ⊆ AddSubgroup.closure (generatorSet p e y W R Q) := by
  have hmul : ∀ x ∈ generatorSet p e y W R Q, ∀ z ∈ generatorSet p e y W R Q, x * z ∈ generatorSet p e y W R Q := by
    rintro _ ⟨u, hu, a, ha, α, β, rfl⟩ _ ⟨u', hu', a', ha', α', β', rfl⟩
    refine ⟨u * u', R.mul_mem hu hu', a + a', Q.add_mem ha ha', α + α', β + β', ?_⟩
    simp only [generator, laurentMonomial_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib, mul_pow]
    ring
  have hcl : ∀ x ∈ AddSubgroup.closure (generatorSet p e y W R Q), ∀ z ∈ AddSubgroup.closure (generatorSet p e y W R Q),
      x * z ∈ AddSubgroup.closure (generatorSet p e y W R Q) := by
    intro x hx z hz
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      induction hz using AddSubgroup.closure_induction with
      | mem z hz => exact AddSubgroup.subset_closure (hmul x hx z hz)
      | zero => rw [mul_zero]; exact zero_mem _
      | add z w _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
      | neg z _ h => rw [mul_neg]; exact neg_mem h
    | zero => rw [zero_mul]; exact zero_mem _
    | add x w _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
    | neg x _ h => rw [neg_mul]; exact neg_mem h
  have hone : (1 : K) ∈ generatorSet p e y W R Q :=
    ⟨1, R.one_mem, 0, Q.zero_mem, 0, 0, by simp [generator, laurentMonomial_eq_prod]⟩
  let S : Subring K :=
    { carrier := AddSubgroup.closure (generatorSet p e y W R Q)
      mul_mem' := fun hx hz => hcl _ hx _ hz
      one_mem' := AddSubgroup.subset_closure hone
      add_mem' := fun hx hz => add_mem hx hz
      zero_mem' := zero_mem _
      neg_mem' := fun hx => neg_mem hx }
  have hle : Subring.closure ({x | ∃ a ∈ R, x = a ^ p} ∪ {f | ∃ a ∈ Q, f = laurentMonomial e a} ∪
      Set.range y ∪ Set.range W) ≤ S := by
    rw [Subring.closure_le]
    rintro z (((⟨u, hu, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨j, rfl⟩) | ⟨l, rfl⟩)
    · exact AddSubgroup.subset_closure ⟨u, hu, 0, Q.zero_mem, 0, 0, by simp [generator, laurentMonomial_eq_prod]⟩
    · exact AddSubgroup.subset_closure ⟨1, R.one_mem, a, ha, 0, 0, by simp [generator]⟩
    · exact AddSubgroup.subset_closure ⟨1, R.one_mem, 0, Q.zero_mem, Pi.single j 1, 0, by
        simp [generator, laurentMonomial_eq_prod, Pi.single_apply, pow_ite]⟩
    · exact AddSubgroup.subset_closure ⟨1, R.one_mem, 0, Q.zero_mem, 0, Pi.single l 1, by
        simp [generator, laurentMonomial_eq_prod, Pi.single_apply, pow_ite]⟩
  intro x hx
  exact hle (hLG hx)

end ConductorSet

universe u

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PBasisConstantCoefficient Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.MonomialGenerators Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.ConductorSet

theorem goodPointIsNormalOfFG_of_existsUniqueTaylorMap (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hT : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ExistsUniqueTaylorMap.{u} p) : GoodPointIsNormalOfFG k := by
  intro K _ _ π A R hAfg hAfr hR hgood f hf
  obtain ⟨C⟩ := hgood
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hLA := logCoordPBasisTaylorIntegralOfFG_of_frobeniusFinite k p K π R ⟨A, hAfg, hAfr, hR⟩ C
  have hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates C.e C.y C.W) := by rw [← ringExpChar.eq K p]; exact hLA.2.1
  obtain ⟨τ1, h0, he, hy, hW⟩ := TaylorMapLogCoordinates.exists_taylorMap_logCoordinates p hT C.e C.y C.W hpb
  have hK : ∀ g ∈ R, CoeffsIn (R : Set K) (TaylorMapLogCoordinates.toPrimeSubfieldAlgHom k p τ1 g) :=
    hLA.2.2 (TaylorMapLogCoordinates.toPrimeSubfieldAlgHom k p τ1) ⟨h0, he, hy, hW⟩
  have hK1 : ∀ g ∈ R, CoeffsIn (R : Set K) (τ1 g) := hK
  have hAR : A ≤ R := Desingularization.LogResolution.BirationalAlgebra.NormalizedBlowupChart.le_of_mem_spec hR
  obtain ⟨c0, hc0R, hc0, hc0f⟩ := exists_ne_zero_mul_pow_mem_of_isIntegral (R := R) (fun x => by
      obtain ⟨a, ha, b, hb, hb0, hx⟩ := hAfr x
      exact ⟨a, hAR ha, b, hAR hb, hb0, hx⟩) hf
  have hcJ : c0 ∈ conductorSet R p f := ⟨hc0R, 0, fun i => hc0f _⟩
  have hML := eq_spanIn_monomials_of_mem_spec p hAfg hR C (TaylorMapLogCoordinates.toPrimeSubfieldAlgHom k p τ1) (conductorSet R p f) h0 ⟨he, hy, hW⟩ hK
    (fun x hx => hx.1) (spanIn_conductorSet R p f) (coeffsIn_conductorSet_of_mem p τ1 h0 hK1)
  obtain ⟨m, hmJ, a, haQ, rfl⟩ : ∃ m, m ∈ conductorSet R p f ∧ ∃ a ∈ C.Q, m = laurentMonomial C.e a := by
    by_contra hno
    have hempty : conductorSet R p f ∩ {m | ∃ a ∈ C.Q, m = laurentMonomial C.e a} = ∅ := by
      ext m
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hno ⟨m, h⟩
    have hc : c0 ∈ Desingularization.LogRegularModels.spanIn R (conductorSet R p f ∩ {m | ∃ a ∈ C.Q, m = laurentMonomial C.e a}) := hML ▸ hcJ
    rw [hempty] at hc
    simp [Desingularization.LogRegularModels.spanIn] at hc
    exact hc0 hc
  obtain ⟨-, n1, hn1⟩ := hmJ
  obtain ⟨N, hN⟩ := SaturatedMonoidPairing.exists_bound_mem_of_nsmul_add_mem C.Q C.fg C.sat a
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hNn : N < p ^ max n1 N :=
    lt_of_lt_of_le (Nat.lt_pow_self hp1) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hen : laurentMonomial C.e a * f ^ (p ^ max n1 N) ∈ R := by
    have := mul_pow_prime_pow_mul_mem_of_le hn1 (le_max_left n1 N) 1
    rwa [mul_one] at this
  have hyR : ∀ j, C.y j ∈ R := fun j => (PthPowerFiniteness.LocalRingParameters.parameters_mem_nonUnits C j).1
  have hWR : ∀ l, C.W l ∈ R := C.res.1
  have hG := subset_closure_generatorSet p R C.e C.y C.W C.Q (by
    have h := hLA.1
    unfold IsGeneratedByPthPowersAndMonomials at h
    rwa [ringExpChar.eq K p] at h)
  have hM0 : f ^ (p ^ max n1 N) ∈ Desingularization.LogRegularModels.spanIn R (monomialGenerators p C.e C.Q a 0) := by
    have e1 : f ^ (p ^ max n1 N) = (laurentMonomial C.e a * f ^ (p ^ max n1 N)) * laurentMonomial C.e (-a) := by
      rw [mul_comm (laurentMonomial C.e a), mul_assoc, ← laurentMonomial_add, add_neg_cancel, laurentMonomial_eq_prod]
      simp
    rw [e1]
    exact mul_mem_spanIn hen ⟨-a, by simp [C.Q.zero_mem], rfl⟩
  have hdesc : ∀ j ≤ max n1 N, f ^ (p ^ (max n1 N - j)) ∈ Desingularization.LogRegularModels.spanIn R (monomialGenerators p C.e C.Q a j) := by
    intro j
    induction j with
    | zero => intro _; simpa using hM0
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have e2 : f ^ (p ^ (max n1 N - j)) = (f ^ (p ^ (max n1 N - (j + 1)))) ^ p := by
        rw [← pow_mul, ← pow_succ]
        congr 2
        omega
      rw [e2] at h1
      exact mem_spanIn_succ_of_pow_mem_spanIn hpb R C.Q a j hyR hWR hG _ h1
  have hfn := hdesc (max n1 N) le_rfl
  rw [Nat.sub_self, pow_zero, pow_one] at hfn
  have hsub : Desingularization.LogRegularModels.spanIn R (monomialGenerators p C.e C.Q a (max n1 N)) ⊆ (R : Set K) := by
    intro x hx
    change x ∈ Submodule.span R _ at hx
    induction hx using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨b, hb, rfl⟩ := hm
      exact PthPowerFiniteness.LocalRingParameters.laurentMonomial_mem_of_mem_monoid C (hN _ hNn b hb)
    | zero => exact R.zero_mem
    | add x z _ _ hx hz => exact R.add_mem hx hz
    | smul t x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem t.2 hx
  exact hsub hfn

theorem goodPointIsNormalOfFG_of_charP (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    GoodPointIsNormalOfFG k :=
  goodPointIsNormalOfFG_of_existsUniqueTaylorMap k p (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.existsUniqueTaylorMap p)

theorem goodPointIsNormalOfFG_of_fFiniteCharPos (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : GoodPointIsNormalOfFG k := by
  have h := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos
  haveI : Fact (ringExpChar k).Prime := ⟨h.1⟩
  haveI : CharP k (ringExpChar k) := h.2
  exact goodPointIsNormalOfFG_of_charP k (ringExpChar k)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
