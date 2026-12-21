module

public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing

@[expose] public section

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
