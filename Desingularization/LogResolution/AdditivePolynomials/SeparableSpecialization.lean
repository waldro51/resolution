module

public import Desingularization.LogResolution.AdditivePolynomials.WeightEchelonBasisExistence
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.SeparablyGenerated

@[expose] public section

section PowCharLinearIndependence

universe u

namespace Desingularization.LogResolution.AnalyticFrames.SeparableSpecialization
open Polynomial

lemma exists_linearIndependent_eq_sum_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ι : Type*} [Fintype ι]
    (w : ι → V) : ∃ (r : ℕ) (e : Fin r → V) (a : ι → Fin r → K),
      LinearIndependent K e ∧ ∀ i, w i = ∑ k, a i k • e k := by
  classical
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent K (Set.range w)
  have hfin : b.Finite := (Set.finite_range w).subset hb
  letI := hfin.fintype
  let eq := Fintype.equivFin b
  have hw : ∀ i, w i ∈ Submodule.span K (Set.range fun k => (eq.symm k : V)) := by
      intro i
      have : Set.range (fun k => (eq.symm k : V)) = b := by
        ext x; constructor
        · rintro ⟨k, rfl⟩; exact (eq.symm k).2
        · intro hx; exact ⟨eq ⟨x, hx⟩, by simp⟩
      rw [this, hspan]; exact Submodule.subset_span ⟨i, rfl⟩
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun K).1 (hw i)
  exact ⟨Fintype.card b, fun k => (eq.symm k : V), a, hli.comp _ eq.symm.injective,
    fun i => (ha i).symm⟩

variable (p : ℕ) [Fact p.Prime]

lemma eq_zero_of_sum_mul_pow_char_of_linearIndependent {K : Type*} [Field K] [CharP K p] {t : ℕ} {ι : Type*} [Fintype ι]
    (a : Fin t → ι → K) (ha : LinearIndependent K a) (c : Fin t → K)
    (hc : ∀ m, ∑ i, c i * a i m ^ p = 0) : c = 0 := by
  classical
  funext j
  have hj : a j ∉ Submodule.span K (a '' {i | i ≠ j}) :=
    ha.notMem_span_image (s := {i | i ≠ j}) (by simp)
  obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hj inferInstance
  have hzero : ∀ i, i ≠ j → f (a i) = 0 := by
    intro i hi
    have : f (a i) ∈ (Submodule.span K (a '' {i | i ≠ j})).map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, hi, rfl⟩)
    simp only [hf2, Submodule.mem_bot] at this; exact this
  set w : ι → K := fun m => f (fun j => if m = j then 1 else 0)
  have hfx : ∀ x : ι → K, f x = ∑ m, w m * x m := by
    intro x; rw [LinearMap.pi_apply_eq_sum_univ f x]; simp only [smul_eq_mul, w, mul_comm]
  have key : ∀ i, (f (a i)) ^ p = ∑ m, w m ^ p * a i m ^ p := by
    intro i; rw [hfx, sum_pow_char]; simp [mul_pow]
  have h0 : ∑ i, c i * (f (a i)) ^ p = 0 := by
    simp_rw [key, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ => ?_
    have := hc m
    calc ∑ i, c i * (w m ^ p * a i m ^ p) = w m ^ p * ∑ i, c i * a i m ^ p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [this, mul_zero]
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [hzero i hi, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero])
    (by simp)] at h0
  have : (f (a j)) ^ p ≠ 0 := pow_ne_zero _ hf1
  simpa [this] using h0

lemma eq_zero_of_sum_map_mul_pow_char_of_isSeparableHom {κ E : Type u} [Field κ] [Field E] [CharP κ p] (φ : κ →+* E) (hφ : IsSeparableHom p φ)
    {t : ℕ} {ι : Type*} [Fintype ι] (v : Fin t → ι → E)
    (hv : ∀ d : Fin t → κ, (∀ m, ∑ i, φ (d i) * v i m = 0) → d = 0) (c : Fin t → κ)
    (hc : ∀ m, ∑ i, φ (c i) * v i m ^ p = 0) : c = 0 := by
  classical
  haveI : CharP E p := charP_of_injective_ringHom φ.injective p
  letI : Algebra κ E := φ.toAlgebra
  obtain ⟨r, e, a, he, ha⟩ := exists_linearIndependent_eq_sum_smul (K := κ) (fun im : Fin t × ι => v im.1 im.2)
  have hsm : ∀ (k : κ) (x : E), k • x = φ k * x := fun k x => rfl
  have he' : ∀ c' : Fin r → κ, ∑ k, φ (c' k) * e k = 0 → c' = 0 := by
    intro c' h; funext k
    exact Fintype.linearIndependent_iff.1 he c' (by simpa only [hsm] using h) k
  have hv' : ∀ i m, v i m = ∑ k, φ (a (i, m) k) * e k := fun i m => by
    simpa only [hsm] using ha (i, m)
  have hvp : ∀ i m, v i m ^ p = ∑ k, φ (a (i, m) k ^ p) * e k ^ p := by
    intro i m; rw [hv' i m, sum_pow_char]; simp only [mul_pow, map_pow]
  have h2 : ∀ m k, ∑ i, c i * a (i, m) k ^ p = 0 := by
    intro m
    have h1 := hc m
    have h3 : ∑ k, φ (∑ i, c i * a (i, m) k ^ p) * e k ^ p = 0 := by
      rw [← h1]; simp_rw [hvp, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul]; ring
    have := hφ r e he' _ h3
    intro k; exact congrFun this k
  let A : Fin t → ι × Fin r → κ := fun i mk => a (i, mk.1) mk.2
  have hA : LinearIndependent κ A := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : g = 0 := hv g (fun m => by
      have hmk : ∀ k, ∑ i, g i * a (i, m) k = 0 := fun k => by
        have := congrFun hg (m, k); simpa [A, Finset.sum_apply] using this
      calc ∑ i, φ (g i) * v i m = ∑ k, φ (∑ i, g i * a (i, m) k) * e k := by
            simp_rw [hv', Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_mul]; ring
        _ = 0 := by simp [hmk])
    intro i; simp [hg0]
  exact eq_zero_of_sum_mul_pow_char_of_linearIndependent p A hA c (fun mk => h2 mk.1 mk.2)

lemma eq_zero_of_sum_C_mul_pow_char_polynomial {κ E : Type u} [Field κ] [Field E] [CharP κ p] (φ : κ →+* E) (hφ : IsSeparableHom p φ)
    {t : ℕ} (P : Fin t → E[X]) (hP : ∀ d : Fin t → κ, ∑ i, C (φ (d i)) * P i = 0 → d = 0)
    (c : Fin t → κ) (hc : ∑ i, C (φ (c i)) * P i ^ p = 0) : c = 0 := by
  classical
  haveI : CharP E p := charP_of_injective_ringHom φ.injective p
  set N := ∑ i, (P i).natDegree + 1
  have hdeg : ∀ i n, N ≤ n → (P i).coeff n = 0 := fun i n hn =>
    coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (by
      have := Finset.single_le_sum (f := fun i => (P i).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      omega) hn)
  refine eq_zero_of_sum_map_mul_pow_char_of_isSeparableHom p φ hφ (fun i (m : Fin N) => (P i).coeff m) ?_ c ?_
  · intro d hd; apply hP; ext n
    simp only [finsetSum_coeff, coeff_C_mul, coeff_zero]
    by_cases hn : n < N
    · exact hd ⟨n, hn⟩
    · exact Finset.sum_eq_zero fun i _ => by rw [hdeg i n (not_lt.1 hn), mul_zero]
  · intro m
    have := congrArg (fun f => AddMonoidAlgebra.coeff f ((m : ℕ) * p)) hc
    simp only [finsetSum_coeff, coeff_C_mul, coeff_zero] at this
    have hpow : ∀ i, (P i ^ p).coeff ((m : ℕ) * p) = (P i).coeff m ^ p := fun i => by
      rw [← map_frobenius_expand, coeff_map, coeff_expand_mul (Fact.out : p.Prime).pos,
        frobenius_def]
    simpa only [hpow] using this

theorem isSeparableHom_algebraMap_ratFunc_comp {κ E : Type u} [Field κ] [Field E] [CharP κ p] (φ : κ →+* E) (hφ : IsSeparableHom p φ) :
    IsSeparableHom p ((algebraMap E (RatFunc E)).comp φ) := by
  classical
  intro t x hx c hc
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors E[X]) Finset.univ x
  choose P hP using fun i => hb i (Finset.mem_univ i)
  set B := algebraMap E[X] (RatFunc E) b
  have hB : B ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  have hPx : ∀ i, algebraMap E[X] (RatFunc E) (P i) = B * x i := fun i => by
    rw [hP i, Algebra.smul_def]
  have hC : ∀ k : κ, algebraMap E[X] (RatFunc E) (C (φ k)) =
      (algebraMap E (RatFunc E)).comp φ k := fun k => by
    rw [RingHom.comp_apply]; exact RatFunc.algebraMap_C (φ k)
  apply eq_zero_of_sum_C_mul_pow_char_polynomial p φ hφ P ?_ c ?_
  · intro d hd
    apply hx d
    have h1 := congrArg (algebraMap E[X] (RatFunc E)) hd
    simp only [map_sum, map_mul, hC, hPx, map_zero] at h1
    have h2 : B * ∑ i, ((algebraMap E (RatFunc E)).comp φ (d i)) * x i = 0 := by
      rw [Finset.mul_sum, ← h1]; exact Finset.sum_congr rfl fun i _ => by ring
    exact (mul_eq_zero.1 h2).resolve_left hB
  · apply IsFractionRing.injective E[X] (RatFunc E)
    simp only [map_sum, map_mul, map_pow, hC, hPx, map_zero]
    calc ∑ i, (algebraMap E (RatFunc E)).comp φ (c i) * (B * x i) ^ p
        = B ^ p * ∑ i, (algebraMap E (RatFunc E)).comp φ (c i) * x i ^ p := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hc, mul_zero]

end Desingularization.LogResolution.AnalyticFrames.SeparableSpecialization

end PowCharLinearIndependence

section SeparableClosurePBasis

universe u

namespace Desingularization.LogResolution.AnalyticFrames.SeparableSpecialization
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

variable (p : ℕ) [Fact p.Prime]

lemma eq_zero_of_isPBasis_sum_eq_zero {K : Type u} [Field K] {j : ℕ} {u : Fin j → K} (hu : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p u)
    (a : (Fin j → Fin p) → K) (ha : ∑ I, (∏ s, u s ^ (I s : ℕ)) * a I ^ p = 0) : a = 0 := by
  obtain ⟨a0, -, huniq⟩ := hu 0
  have h1 := huniq a ha.symm
  have h2 := huniq 0 (by simp [zero_pow (Fact.out : p.Prime).ne_zero])
  rw [h1, h2]

lemma isPBasis_algebraMap_of_isSeparable {K L : Type u} [Field K] [Field L] [Algebra K L] [Algebra.IsSeparable K L] [CharP K p]
    {j : ℕ} (u : Fin j → K) (hu : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p u) : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p (fun s => algebraMap K L (u s)) := by
  classical
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  haveI : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  have hmon : ∀ I : Fin j → Fin p, (∏ s, algebraMap K L (u s) ^ (I s : ℕ)) =
      algebraMap K L (∏ s, u s ^ (I s : ℕ)) := fun I => by simp [map_prod, map_pow]
  have hz : ∀ z : (Fin j → Fin p) → L,
      ∑ I, (∏ s, algebraMap K L (u s) ^ (I s : ℕ)) * z I ^ p = 0 → z = 0 := by
    intro z hz
    obtain ⟨r, e, a, he, ha⟩ := exists_linearIndependent_eq_sum_smul (K := K) z
    have hep : LinearIndependent K (fun k => e k ^ p ^ 1) :=
      he.map_pow_expChar_pow_of_isSeparable p 1
    have hsum : ∑ k, (∑ I, (∏ s, u s ^ (I s : ℕ)) * a I k ^ p) • e k ^ p ^ 1 = 0 := by
      rw [← hz]; simp_rw [ha, sum_pow_char, smul_pow, Finset.mul_sum, pow_one]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun I _ => ?_
      rw [hmon, Algebra.smul_def, Algebra.smul_def, map_mul, map_pow]; ring
    have hk := Fintype.linearIndependent_iff.1 hep _ hsum
    funext I
    rw [ha I]
    have : ∀ k, a I k = 0 := fun k => congrFun (eq_zero_of_isPBasis_sum_eq_zero p hu (fun I => a I k) (hk k)) I
    simp [this]
  intro y
  have hspan : Submodule.span K (Set.range fun x : L => x ^ p ^ 1) = ⊤ :=
    Field.span_map_pow_expChar_pow_eq_top_of_isSeparable p 1 (v := id) (by simp)
  have hy : y ∈ Submodule.span K (Set.range fun x : L => x ^ p ^ 1) := hspan ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hy
  choose b hb _ using fun w : L => hu (c w)
  refine ⟨fun I => ∑ w ∈ c.support, algebraMap K L (b w I) * w, ?_, ?_⟩
  · simp only
    rw [← hc, Finsupp.sum]
    simp_rw [sum_pow_char, mul_pow, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hb w, Algebra.smul_def, map_sum, Finset.sum_mul, pow_one]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hmon, map_mul, map_pow]; ring
  · intro a' ha'
    have h0 := hz (fun I => a' I - ∑ w ∈ c.support, algebraMap K L (b w I) * w) ?_
    · funext I; exact sub_eq_zero.1 (congrFun h0 I)
    · have e1 := ha'
      simp_rw [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
      rw [← e1, sub_eq_zero]
      rw [← hc, Finsupp.sum]
      simp_rw [sum_pow_char, mul_pow, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun w _ => ?_).symm
      rw [hb w, Algebra.smul_def, map_sum, Finset.sum_mul, pow_one]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [hmon, map_mul, map_pow]; ring

theorem exists_separableClosure_extension_isSeparableHom {κ E : Type u} [Field κ] [Field E] [CharP κ p] (φ : κ →+* E) (j : ℕ)
    (u : Fin j → κ) (hu : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p u) (hφu : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p (fun i => φ (u i))) :
    ∃ φ' : SeparableClosure κ →+* SeparableClosure E, IsSeparableHom p φ' ∧
      ∀ x, φ' (algebraMap κ _ x) = algebraMap E _ (φ x) := by
  classical
  haveI : CharP E p := charP_of_injective_ringHom φ.injective p
  haveI : CharP (SeparableClosure E) p :=
    charP_of_injective_algebraMap (algebraMap E (SeparableClosure E)).injective p
  letI : Algebra κ (SeparableClosure E) := ((algebraMap E (SeparableClosure E)).comp φ).toAlgebra
  let f : SeparableClosure κ →ₐ[κ] SeparableClosure E := IsSepClosed.lift
  have hf : ∀ x, f (algebraMap κ _ x) = algebraMap E _ (φ x) := fun x => f.commutes x
  refine ⟨f.toRingHom, ?_, hf⟩
  have hks := isPBasis_algebraMap_of_isSeparable p (L := SeparableClosure κ) u hu
  have hes := isPBasis_algebraMap_of_isSeparable p (L := SeparableClosure E) (fun i => φ (u i)) hφu
  intro t x hx c hc
  choose cc hcc _ using fun i => hks (c i)
  have hI : ∀ I : Fin j → Fin p, ∑ i, f (cc i I) * x i = 0 := by
    have h0 := eq_zero_of_isPBasis_sum_eq_zero p hes (fun I => ∑ i, f (cc i I) * x i) ?_
    · exact fun I => congrFun h0 I
    · rw [← hc]
      simp_rw [sum_pow_char, mul_pow, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [hcc i]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_mul, map_prod, map_pow,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ => ?_
      simp only [hf]; ring
  funext i
  rw [hcc i]
  have : ∀ I, cc i I = 0 := fun I => congrFun (hx (fun i => cc i I) (hI I)) i
  simp [this, zero_pow (Fact.out : p.Prime).ne_zero]

end Desingularization.LogResolution.AnalyticFrames.SeparableSpecialization

end SeparableClosurePBasis

section SpecializationAlgHom

universe u

namespace Desingularization.LogResolution.AnalyticFrames.SeparableSpecialization
open Polynomial

lemma nonempty_adjoin_algHom_of_eval_eq_zero {κ E : Type u} [Field κ] [CommRing E] [Algebra κ E] (s : Finset E) (c : s → κ)
    (h : ∀ P : MvPolynomial s κ, MvPolynomial.aeval (fun i : s => (i : E)) P = 0 →
      MvPolynomial.eval c P = 0) :
    Nonempty (Algebra.adjoin κ (s : Set E) →ₐ[κ] κ) := by
  classical
  let A := Algebra.adjoin κ (s : Set E)
  let f : MvPolynomial s κ →ₐ[κ] A :=
    MvPolynomial.aeval fun i : s => (⟨i, Algebra.subset_adjoin i.2⟩ : A)
  have hval : ∀ P, ((f P : A) : E) = MvPolynomial.aeval (fun i : s => (i : E)) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [f]
    | add P Q hP hQ => simp only [map_add, Subalgebra.coe_add, hP, hQ]
    | mul_X P i hP => simp only [map_mul, Subalgebra.coe_mul, hP, f, MvPolynomial.aeval_X]
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ Algebra.adjoin κ (Set.range fun i : s => (i : E)) := by
      rwa [show (Set.range fun i : s => (i : E)) = (s : Set E) from by ext; simp]
    rw [Algebra.adjoin_range_eq_range_aeval] at hy'
    obtain ⟨P, hP⟩ := hy'
    exact ⟨P, Subtype.ext (by rw [hval]; exact hP)⟩
  let e := Ideal.quotientKerAlgEquivOfSurjective hsurj
  let l : (MvPolynomial s κ ⧸ RingHom.ker f) →ₐ[κ] κ :=
    Ideal.Quotient.liftₐ (RingHom.ker f) (MvPolynomial.aeval c) (fun P hP => by
      show MvPolynomial.aeval c P = 0
      rw [MvPolynomial.aeval_eq_eval]
      apply h
      rw [← hval]
      have : f P = 0 := hP
      rw [this]; rfl)
  exact ⟨l.comp e.symm.toAlgHom⟩

lemma exists_clear_denominators_aeval {κ R : Type u} [Field κ] [CommRing R] [Algebra κ R] {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ κ) (Q d : σ → R) :
    ∃ H : R, ∀ (L : Type u) [Field L] [Algebra κ L] (γ : R →+* L),
      (∀ k, γ (algebraMap κ R k) = algebraMap κ L k) → (∀ i, γ (d i) ≠ 0) →
      γ H = (∏ i, γ (d i) ^ P.totalDegree) *
        MvPolynomial.aeval (fun i => γ (Q i) / γ (d i)) P := by
  classical
  refine ⟨∑ α ∈ P.support, algebraMap κ R (P.coeff α) *
    ∏ i, (Q i ^ α i * d i ^ (P.totalDegree - α i)), ?_⟩
  intro L _ _ γ hγ hd
  have hle : ∀ α ∈ P.support, ∀ i, α i ≤ P.totalDegree := by
    intro α hα i
    refine le_trans ?_ (MvPolynomial.le_totalDegree hα)
    by_cases hi : i ∈ α.support
    · exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) hi
    · simp [Finsupp.notMem_support_iff.1 hi]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [map_mul, hγ, map_prod]
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hαi := hle α hα i
  rw [map_mul, map_pow, map_pow, div_pow]
  have hdi : γ (d i) ^ α i ≠ 0 := pow_ne_zero _ (hd i)
  rw [show P.totalDegree = (P.totalDegree - α i) + α i by omega, pow_add]
  field_simp
  rw [Nat.add_sub_cancel]

lemma exists_bezout_derivative_of_separable {C K : Type*} [CommRing C] [IsDomain C] [Field K] [Algebra C K]
    [IsFractionRing C K] (G : C[X]) (hsep : (G.map (algebraMap C K)).Separable) :
    ∃ (U V : C[X]) (D : C), D ≠ 0 ∧ U * G + V * derivative G = Polynomial.C D := by
  classical
  obtain ⟨u, w, huw⟩ := hsep
  obtain ⟨bu, hbu, hu⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors C) u
  obtain ⟨bw, hbw, hw⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors C) w
  refine ⟨Polynomial.C bw * IsLocalization.integerNormalization (nonZeroDivisors C) u,
    Polynomial.C bu * IsLocalization.integerNormalization (nonZeroDivisors C) w, bu * bw,
    mul_ne_zero (nonZeroDivisors.ne_zero hbu) (nonZeroDivisors.ne_zero hbw), ?_⟩
  apply Polynomial.map_injective _ (IsFractionRing.injective C K)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hu, hw,
    ← Polynomial.derivative_map]
  rw [← IsScalarTower.algebraMap_smul K bu u, ← IsScalarTower.algebraMap_smul K bw w,
    Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
  calc Polynomial.C (algebraMap C K bw) * (Polynomial.C (algebraMap C K bu) * u) *
        G.map (algebraMap C K) + Polynomial.C (algebraMap C K bu) *
        (Polynomial.C (algebraMap C K bw) * w) * derivative (G.map (algebraMap C K))
      = Polynomial.C (algebraMap C K bu) * Polynomial.C (algebraMap C K bw) *
        (u * G.map (algebraMap C K) + w * derivative (G.map (algebraMap C K))) := by ring
    _ = _ := by rw [huw, mul_one, map_mul, Polynomial.C_mul]

lemma infinite_of_isSepClosed (κ : Type*) [Field κ] [IsSepClosed κ] : Infinite κ := by
  classical
  by_contra hinf
  haveI : Finite κ := not_infinite_iff_finite.1 hinf
  haveI := Fintype.ofFinite κ
  set q := Fintype.card κ
  have hq : 1 < q := Fintype.one_lt_card
  set f : κ[X] := X ^ q - (X + 1)
  have hdeg : f.degree = q := by
    rw [degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
    calc (X + 1 : κ[X]).degree ≤ 1 := by
          rw [← C_1, degree_X_add_C]
      _ < q := by exact_mod_cast hq
  have hder : derivative f = -1 := by
    have hq0 : (q : κ) = 0 := FiniteField.cast_card_eq_zero κ
    simp [f, derivative_X_pow, hq0]
  have hsep : f.Separable := by
    rw [Polynomial.Separable, hder]; exact isCoprime_one_right.neg_right
  obtain ⟨r, hr⟩ := IsSepClosed.exists_root f (by rw [hdeg]; exact_mod_cast (by omega : q ≠ 0)) hsep
  have : r ^ q - (r + 1) = 0 := by simpa [f] using hr
  rw [FiniteField.pow_card] at this
  simp at this

lemma exists_algHom_ne_zero_of_mvPolynomial_equiv {κ C : Type*} [Field κ] [Infinite κ] [CommRing C] [Algebra κ C] {σ : Type*}
    (e : MvPolynomial σ κ ≃ₐ[κ] C) (x : C) (hx : x ≠ 0) : ∃ χ : C →ₐ[κ] κ, χ x ≠ 0 := by
  have h1 : e.symm x ≠ 0 := by simpa using hx
  by_contra hall
  push Not at hall
  apply h1
  apply MvPolynomial.funext
  intro a
  have := hall ((MvPolynomial.aeval a).comp e.symm.toAlgHom)
  simpa [MvPolynomial.coe_aeval_eq_eval] using this

end Desingularization.LogResolution.AnalyticFrames.SeparableSpecialization

end SpecializationAlgHom

section SeparableRootExistence

universe u

namespace Desingularization.LogResolution.AnalyticFrames.SeparableSpecialization
open Polynomial

lemma exists_eval_eq_zero_of_aeval_eq_zero_of_isSeparable {κ F K : Type u} [Field κ] [IsSepClosed κ] [Field F] [Algebra κ F]
    (C : Subalgebra κ F) {σ : Type*} (e : MvPolynomial σ κ ≃ₐ[κ] C) [IsIntegrallyClosed C]
    [Field K] [Algebra C K] [IsFractionRing C K] [Algebra K F] [IsScalarTower C K F]
    (θ : F) (hθ : IsIntegral C θ) (hsθ : IsSeparable K θ)
    {ι : Type*} [Fintype ι] (z : ι → F) (hz : ∀ i, ∃ P : K[X], aeval θ P = z i) :
    ∃ c : ι → κ, ∀ P : MvPolynomial ι κ, MvPolynomial.aeval z P = 0 →
      MvPolynomial.eval c P = 0 := by
  classical
  haveI := infinite_of_isSepClosed κ
  set G := minpoly C θ with hG
  obtain ⟨U, V, D, hD, hUV⟩ := exists_bezout_derivative_of_separable (K := K) G (by
    rw [hG, ← minpoly.isIntegrallyClosed_eq_field_fractions' K hθ]; exact hsθ)
  choose P hP using hz
  choose b hbmem hb using fun i =>
    IsLocalization.integerNormalization_spec (nonZeroDivisors C) (P i)
  set Q : ι → C[X] := fun i => IsLocalization.integerNormalization (nonZeroDivisors C) (P i)
  have hQ : ∀ i, aeval θ (Q i) = algebraMap C F (b i) * z i := by
    intro i
    rw [← Polynomial.aeval_map_algebraMap K, hb i, ← IsScalarTower.algebraMap_smul K (b i) (P i),
      map_smul, hP i, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  have hb0 : ∀ i, b i ≠ 0 := fun i => nonZeroDivisors.ne_zero (hbmem i)
  have hinjCF : Function.Injective (algebraMap C F) := Subtype.val_injective
  obtain ⟨χ, hχ⟩ := exists_algHom_ne_zero_of_mvPolynomial_equiv e (D * ∏ i, b i)
    (mul_ne_zero hD (Finset.prod_ne_zero_iff.2 fun i _ => hb0 i))
  rw [map_mul, map_prod] at hχ
  have hχD : χ D ≠ 0 := left_ne_zero_of_mul hχ
  have hχb : ∀ i, χ (b i) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hχ) i (Finset.mem_univ i)
  set Gχ := G.map χ.toRingHom
  have hmon : Gχ.Monic := (minpoly.monic hθ).map _
  have hdeg : Gχ.degree ≠ 0 := by
    rw [degree_eq_natDegree hmon.ne_zero, (minpoly.monic hθ).natDegree_map]
    have := minpoly.natDegree_pos hθ
    exact_mod_cast this.ne'
  have hsepχ : Gχ.Separable := by
    have h1 := congrArg (Polynomial.map χ.toRingHom) hUV
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map] at h1
    refine ⟨Polynomial.C (χ D)⁻¹ * U.map χ.toRingHom, Polynomial.C (χ D)⁻¹ * V.map χ.toRingHom, ?_⟩
    calc Polynomial.C (χ D)⁻¹ * U.map χ.toRingHom * Gχ +
          Polynomial.C (χ D)⁻¹ * V.map χ.toRingHom * derivative Gχ
        = Polynomial.C (χ D)⁻¹ * (U.map χ.toRingHom * Gχ + V.map χ.toRingHom * derivative Gχ) := by
          ring
      _ = 1 := by
          rw [h1, ← Polynomial.C_mul]
          simp [hχD]
  obtain ⟨r, hr⟩ := IsSepClosed.exists_root Gχ hdeg hsepχ
  let β : C[X] →+* κ := Polynomial.eval₂RingHom χ.toRingHom r
  have hker : ∀ H : C[X], aeval θ H = 0 → β H = 0 := by
    intro H hH
    obtain ⟨H', rfl⟩ := minpoly.isIntegrallyClosed_dvd hθ hH
    have : β G = 0 := by
      show Polynomial.eval₂ χ.toRingHom r G = 0
      rw [← Polynomial.eval_map]; exact hr
    rw [map_mul, this, zero_mul]
  refine ⟨fun i => β (Q i) / χ (b i), ?_⟩
  intro Pm hPm
  obtain ⟨H, hH⟩ := exists_clear_denominators_aeval (R := C[X]) Pm Q (fun i => Polynomial.C (b i))
  have hF := hH F (aeval θ).toRingHom (fun k => by
      simp [Polynomial.algebraMap_apply, ← IsScalarTower.algebraMap_apply])
    (fun i => by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      exact fun h => hb0 i (hinjCF (by rw [h, map_zero])))
  have hzi : ∀ i, (aeval θ).toRingHom (Q i) / (aeval θ).toRingHom (Polynomial.C (b i)) = z i := by
    intro i
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, hQ]
    have : algebraMap C F (b i) ≠ 0 := fun h => hb0 i (hinjCF (by rw [h, map_zero]))
    field_simp
  simp only [hzi, hPm, mul_zero] at hF
  have hβ := hH κ β (fun k => by
      simp [β, Polynomial.algebraMap_apply]) (fun i => by simpa [β] using hχb i)
  rw [hker H hF] at hβ
  have hprod : (∏ i, β (Polynomial.C (b i)) ^ Pm.totalDegree) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (by simpa [β] using hχb i)
  have hβ' := (mul_eq_zero.1 hβ.symm).resolve_left hprod
  rw [← MvPolynomial.coe_aeval_eq_eval]
  simpa [β] using hβ'

end Desingularization.LogResolution.AnalyticFrames.SeparableSpecialization

end SeparableRootExistence

section SeparableHomAdjoin

universe u

namespace Desingularization.LogResolution.AnalyticFrames.SeparableSpecialization
open Polynomial
open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin

variable (p : ℕ) [Fact p.Prime]

lemma linearIndependent_pow_of_isSeparableHom {κ E : Type u} [Field κ] [Field E] [Algebra κ E] (hsep : IsSeparableHom p (algebraMap κ E))
    {ι : Type*} [Finite ι] (x : ι → E) (hx : LinearIndependent κ x) :
    LinearIndependent κ (fun i => x i ^ p) := by
  classical
  haveI := Fintype.ofFinite ι
  let eq := Fintype.equivFin ι
  let y : Fin (Fintype.card ι) → E := fun k => x (eq.symm k)
  have hy : ∀ c : Fin (Fintype.card ι) → κ, ∑ k, algebraMap κ E (c k) * y k = 0 → c = 0 := by
    intro c hc
    funext k
    have := Fintype.linearIndependent_iff.1 (hx.comp _ eq.symm.injective) c
      (by simp only [Algebra.smul_def, Function.comp_apply]; exact hc)
    exact this k
  have h2 := hsep _ y hy
  have h3 : LinearIndependent κ (fun k => y k ^ p) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have := h2 c (by simpa only [Algebra.smul_def] using hc)
    intro k
    exact congrFun this k
  have h4 := h3.comp _ eq.injective
  convert h4 using 1
  funext i
  simp [y]

theorem nonempty_adjoin_algHom_of_isSeparableHom {κ E : Type u} [Field κ] [Field E] [CharP κ p] [IsSepClosed κ] [Algebra κ E]
    (hsep : IsSeparableHom p (algebraMap κ E)) (s : Finset E) :
    Nonempty (Algebra.adjoin κ (s : Set E) →ₐ[κ] κ) := by
  classical
  haveI : ExpChar κ p := ExpChar.prime (Fact.out : p.Prime)
  let F := IntermediateField.adjoin κ (s : Set E)
  haveI : Algebra.EssFiniteType κ F := by
    haveI : Algebra.FiniteType κ (Algebra.adjoin κ (s : Set E)) := .adjoin_of_finite s.finite_toSet
    haveI : Algebra.EssFiniteType (Algebra.adjoin κ (s : Set E)) F :=
      .of_isLocalization _ (nonZeroDivisors _)
    exact .comp _ (Algebra.adjoin κ (s : Set E)) _
  have H : ∀ s0 : Finset F, LinearIndepOn κ _root_.id (s0 : Set F) →
      LinearIndepOn κ (· ^ p) (s0 : Set F) := by
    intro s0 hs0
    have h1 : LinearIndependent κ (fun x : (s0 : Set F) => ((x : F) : E)) :=
      LinearIndependent.map' hs0 F.val.toLinearMap
        (LinearMap.ker_eq_bot_of_injective F.val.injective)
    have h2 := linearIndependent_pow_of_isSeparableHom p hsep _ h1
    refine LinearIndependent.of_comp F.val.toLinearMap ?_
    convert h2 using 1
    funext i
    rfl
  obtain ⟨t, ht, hts⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType
      (k := κ) (K := F) p (Fact.out : p.Prime) H
  have hT : Set.range ((↑) : t → F) = (t : Set F) := by ext; simp
  rw [← hT] at hts
  let K := IntermediateField.adjoin κ (Set.range ((↑) : t → F))
  let C := Algebra.adjoin κ (Set.range ((↑) : t → F))
  let e : MvPolynomial t κ ≃ₐ[κ] C := ht.1.aevalEquiv
  haveI : UniqueFactorizationMonoid C := e.toMulEquiv.uniqueFactorizationMonoid inferInstance
  haveI halg : Algebra.IsAlgebraic K F := ht.isAlgebraic_field
  let S' : Set F := ((↑) : F → E) ⁻¹' (s : Set E)
  have hS'fin : S'.Finite := s.finite_toSet.preimage Subtype.val_injective.injOn
  have hKtop : IntermediateField.adjoin K S' = ⊤ := by
    rw [eq_top_iff]
    intro y _
    let M := (IntermediateField.adjoin K S').restrictScalars κ
    have hle : F ≤ M.map F.val := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      exact (IntermediateField.mem_map M).2 ⟨⟨x, IntermediateField.subset_adjoin κ _ hx⟩,
        IntermediateField.subset_adjoin K S' (show _ ∈ (s : Set E) from hx), rfl⟩
    obtain ⟨y', hy', hyy⟩ := (IntermediateField.mem_map M).1 (hle y.2)
    have : y' = y := Subtype.val_injective hyy
    rw [← this]
    exact hy'
  haveI : FiniteDimensional K F := by
    haveI : Finite S' := hS'fin.to_subtype
    have h1 : FiniteDimensional K (IntermediateField.adjoin K S') :=
      IntermediateField.finiteDimensional_adjoin
        (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral)
    rw [hKtop] at h1
    exact (IntermediateField.topEquiv (F := K) (E := F)).toLinearEquiv.finiteDimensional
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K F
  haveI : Algebra.IsAlgebraic C F := Algebra.IsAlgebraic.trans C K F
  obtain ⟨y, hy0, hyint⟩ :=
    IsAlgebraic.exists_integral_multiple (Algebra.IsAlgebraic.isAlgebraic (R := C) α)
  set θ : F := y • α with hθdef
  have hyF : algebraMap C F y ≠ 0 := fun h => hy0 (Subtype.val_injective (by
    rw [show (y : F) = algebraMap C F y from rfl, h]; rfl))
  have hθtop : K⟮θ⟯ = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
    have h1 : α = (algebraMap C F y)⁻¹ * θ := by
      rw [hθdef, Algebra.smul_def, ← mul_assoc, inv_mul_cancel₀ hyF, one_mul]
    rw [h1]
    refine mul_mem ?_ (IntermediateField.mem_adjoin_simple_self K θ)
    rw [IsScalarTower.algebraMap_apply C K F y, ← map_inv₀]
    exact IntermediateField.algebraMap_mem _ _
  have hθK : IsIntegral K θ := (Algebra.IsAlgebraic.isAlgebraic (R := K) θ).isIntegral
  have hz : ∀ z : F, ∃ P : K[X], aeval θ P = z := by
    intro z
    have hz' : z ∈ K⟮θ⟯ := hθtop ▸ IntermediateField.mem_top
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθK.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hz'
    obtain ⟨P, hP⟩ := hz'
    exact ⟨P, hP⟩
  have hsθ : IsSeparable K θ := Algebra.IsSeparable.isSeparable K θ
  let z : s → F := fun i => ⟨i, IntermediateField.subset_adjoin κ _ i.2⟩
  haveI i1 : IsFractionRing C K := inferInstance
  haveI i2 : IsScalarTower C K F := inferInstance
  haveI i3 : IsIntegrallyClosed C := UniqueFactorizationMonoid.instIsIntegrallyClosed
  obtain ⟨c, hc⟩ := exists_eval_eq_zero_of_aeval_eq_zero_of_isSeparable (K := K) C e θ hyint hsθ z (fun i => hz (z i))
  refine nonempty_adjoin_algHom_of_eval_eq_zero s c (fun P hP => hc P ?_)
  have hval : ∀ Q : MvPolynomial s κ,
      ((MvPolynomial.aeval z Q : F) : E) = MvPolynomial.aeval (fun i : s => (i : E)) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add P Q hP hQ => simp only [map_add, IntermediateField.coe_add, hP, hQ]
    | mul_X P i hP => simp only [map_mul, IntermediateField.coe_mul, hP, MvPolynomial.aeval_X, z]
  apply Subtype.val_injective
  rw [hval, hP]
  rfl

end Desingularization.LogResolution.AnalyticFrames.SeparableSpecialization

end SeparableHomAdjoin

section SeparableSpecialization

universe u

namespace Desingularization.LogResolution.AnalyticFrames.SeparableSpecialization

variable (p : ℕ) [Fact p.Prime]

theorem exists_algHom_adjoin_ne_zero_of_isSeparableHom {κ E : Type u} [Field κ] [Field E] [CharP κ p] [IsSepClosed κ] [Algebra κ E]
    (hsep : IsSeparableHom p (algebraMap κ E)) (s : Finset E) (g : Algebra.adjoin κ (s : Set E))
    (hg : g ≠ 0) : ∃ ψ : Algebra.adjoin κ (s : Set E) →ₐ[κ] κ, ψ g ≠ 0 := by
  classical
  obtain ⟨ψ'⟩ := nonempty_adjoin_algHom_of_isSeparableHom p hsep (insert ((g : E)⁻¹) s)
  have hle : Algebra.adjoin κ (s : Set E) ≤
      Algebra.adjoin κ ((insert ((g : E)⁻¹) s : Finset E) : Set E) :=
    Algebra.adjoin_mono (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)
  refine ⟨ψ'.comp (Subalgebra.inclusion hle), ?_⟩
  have hgE : (g : E) ≠ 0 := fun h => hg (Subtype.ext h)
  let ginv : Algebra.adjoin κ ((insert ((g : E)⁻¹) s : Finset E) : Set E) :=
    ⟨(g : E)⁻¹, Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_insert_self _ _))⟩
  have h1 : Subalgebra.inclusion hle g * ginv = 1 := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_inclusion, Subalgebra.coe_one]
    exact mul_inv_cancel₀ hgE
  intro h0
  have key := congrArg ψ' h1
  rw [map_mul, map_one] at key
  simp only [AlgHom.comp_apply] at h0
  rw [h0, zero_mul] at key
  exact zero_ne_one key

end Desingularization.LogResolution.AnalyticFrames.SeparableSpecialization

namespace Desingularization.LogResolution.AnalyticFrames

theorem separableSpecialization {p : ℕ} [Fact p.Prime] : SeparableSpecialization.{u} p :=
  ⟨fun _ _ _ _ _ _ _ hsep s g hg => SeparableSpecialization.exists_algHom_adjoin_ne_zero_of_isSeparableHom p hsep s g hg,
   fun _ _ _ _ _ φ j u hu hφu => SeparableSpecialization.exists_separableClosure_extension_isSeparableHom p φ j u hu hφu,
   fun _ _ _ _ _ φ hφ => SeparableSpecialization.isSeparableHom_algebraMap_ratFunc_comp p φ hφ⟩

end Desingularization.LogResolution.AnalyticFrames

end SeparableSpecialization
