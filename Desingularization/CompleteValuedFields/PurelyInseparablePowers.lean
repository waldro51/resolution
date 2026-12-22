module

public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.LinearDisjoint

@[expose] public section

section LinearDisjointGalois

open Polynomial IntermediateField
open scoped TensorProduct

namespace Desingularization.NonarchimedeanAnalysis.LinearDisjointness

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

theorem coeff_minpoly_mem_of_normal (G B : IntermediateField F E) [Normal F G] (θ : G) (n : ℕ) :
    (((minpoly B (θ : E)).coeff n : B) : E) ∈ G := by
  set g := minpoly B (θ : E)
  have hint : IsIntegral F (θ : E) :=
    (Algebra.IsIntegral.isIntegral θ).map (IsScalarTower.toAlgHom F G E)
  have hfE0 : (minpoly F (θ : E)).map (algebraMap F E) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have hfG : ((minpoly F θ).map (algebraMap F G)).Splits := Normal.splits inferInstance θ
  have hfE : (minpoly F (θ : E)).map (algebraMap F E) = ((minpoly F θ).map (algebraMap F G)).map
      (algebraMap G E) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    congr 1
    exact minpoly.algebraMap_eq (algebraMap G E).injective θ
  have hdvd : g.map (algebraMap B E) ∣ (minpoly F (θ : E)).map (algebraMap F E) := by
    have := minpoly.dvd_map_of_isScalarTower F B (θ : E)
    have h2 := Polynomial.map_dvd (algebraMap B E) this
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at h2
  have hsplE : ((minpoly F (θ : E)).map (algebraMap F E)).Splits := by
    rw [hfE]; exact hfG.map _
  have hgs : (g.map (algebraMap B E)).Splits := hsplE.of_dvd hfE0 hdvd
  have hgm : (g.map (algebraMap B E)).Monic :=
    (minpoly.monic (hint.tower_top (A := B))).map _
  have hlift : g.map (algebraMap B E) ∈ Polynomial.lifts (algebraMap G E) := by
    refine hgs.mem_lift_of_roots_mem_range hgm _ fun a ha => ?_
    have ha' : a ∈ ((minpoly F (θ : E)).map (algebraMap F E)).roots :=
      Multiset.mem_of_le (Polynomial.roots.le_of_dvd hfE0 hdvd) ha
    rw [hfE, hfG.roots_map] at ha'
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.mp ha'
    exact ⟨b, rfl⟩
  obtain ⟨h, hh⟩ := hlift
  have hh' : h.map (algebraMap G E) = g.map (algebraMap B E) := hh
  have : ((g.coeff n : B) : E) = algebraMap G E (h.coeff n) := by
    rw [← Polynomial.coeff_map, hh', Polynomial.coeff_map]
    rfl
  rw [this]
  exact (h.coeff n).2

theorem linearDisjoint_of_isGalois_finiteDimensional (G B : IntermediateField F E) [IsGalois F G] [FiniteDimensional F G]
    (h : G ⊓ B = ⊥) : G.LinearDisjoint B := by
  let pb := Field.powerBasisOfFiniteOfSeparable F G
  set θ : E := (pb.gen : E) with hθ
  have hint : IsIntegral F θ :=
    (Algebra.IsIntegral.isIntegral pb.gen).map (IsScalarTower.toAlgHom F G E)
  have hl : minpoly B θ ∈ Polynomial.lifts (algebraMap F B) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    have h1 := coeff_minpoly_mem_of_normal G B pb.gen n
    have h2 : (((minpoly B θ).coeff n : B) : E) ∈ G ⊓ B := ⟨h1, ((minpoly B θ).coeff n).2⟩
    rw [h] at h2
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp h2
    exact ⟨c, Subtype.ext hc⟩
  obtain ⟨q, hq, hqdeg, hqm⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hl (minpoly.monic (hint.tower_top (A := B)))
  have hqθ : Polynomial.aeval θ q = 0 := by
    rw [← Polynomial.aeval_map_algebraMap B, hq, minpoly.aeval]
  have hle : (minpoly F θ).natDegree ≤ (minpoly B θ).natDegree := by
    rw [← hqdeg]; exact Polynomial.natDegree_le_natDegree (minpoly.min F θ hqm hqθ)
  have hge : (minpoly B θ).natDegree ≤ (minpoly F θ).natDegree := by
    have := Polynomial.natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower F B θ)
      (Polynomial.map_ne_zero (minpoly.ne_zero hint))
    rwa [Polynomial.natDegree_map] at this
  have hmF : minpoly F θ = minpoly F pb.gen :=
    minpoly.algebraMap_eq (algebraMap G E).injective pb.gen
  have hdim : (minpoly B θ).natDegree = pb.dim := by
    rw [← pb.natDegree_minpoly, ← hmF, le_antisymm hge hle]
  refine LinearDisjoint.of_basis_left pb.basis ?_
  have hli := (linearIndependent_pow (K := B) θ).comp (Fin.cast hdim.symm) (Fin.cast_injective _)
  convert hli using 1
  funext i
  simp [pb.coe_basis, hθ]

theorem linearDisjoint_of_isGalois (M B : IntermediateField F E) [IsGalois F M] (h : M ⊓ B = ⊥) :
    M.LinearDisjoint B := by
  rw [linearDisjoint_iff']
  have : Algebra.IsIntegral F M.toSubalgebra := (inferInstance : Algebra.IsIntegral F M)
  refine Subalgebra.LinearDisjoint.of_linearDisjoint_finite_left _ _ fun A' hA' hfin => ?_
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule F A').FG)
  let t : Set M := Subtype.val ⁻¹' ((fun a : A' => (a : E)) '' (s : Set A'))
  have htf : t.Finite := (s.finite_toSet.image _).preimage Subtype.val_injective.injOn
  have : Finite t := htf.to_subtype
  let G₀ := FiniteGaloisIntermediateField.adjoin F t
  let G : IntermediateField F E := G₀.toIntermediateField.map M.val
  have hGe : G₀.toIntermediateField ≃ₐ[F] G := IntermediateField.equivMap _ M.val
  have : IsGalois F G := IsGalois.of_algEquiv hGe
  have : FiniteDimensional F G := LinearEquiv.finiteDimensional hGe.toLinearEquiv
  have hSubgroupLe : G ≤ M := by
    rintro _ ⟨m, -, rfl⟩
    exact m.2
  have hGB : G ⊓ B = ⊥ := le_bot_iff.mp (h ▸ inf_le_inf_right B hSubgroupLe)
  have hld := linearDisjoint_iff'.mp (linearDisjoint_of_isGalois_finiteDimensional G B hGB)
  have hA'G : A' ≤ G.toSubalgebra := by
    intro a ha
    have hmem : (⟨a, ha⟩ : A') ∈ Submodule.span F (s : Set A') := by rw [hs]; trivial
    refine Submodule.span_induction (p := fun (y : A') _ => (y : E) ∈ G) ?_ ?_ ?_ ?_ hmem
    · intro y hy
      have hyM : (y : E) ∈ M := hA' y.2
      refine ⟨⟨y, hyM⟩, ?_, rfl⟩
      apply FiniteGaloisIntermediateField.subset_adjoin
      exact ⟨y, hy, rfl⟩
    · exact G.zero_mem
    · intro y z _ _ hy hz; simpa using G.add_mem hy hz
    · intro c y _ hy; simpa [Algebra.smul_def] using G.mul_mem (G.algebraMap_mem c) hy
  exact hld.of_le_left_of_flat hA'G

theorem exists_ringHom_extend_of_inf_eq_bot {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
    (M B : IntermediateField F E) [IsGalois F M] (h : M ⊓ B = ⊥)
    (halg : ∀ e : E, IsAlgebraic B e) (σ : M →ₐ[F] Ω) (τ : B →ₐ[F] Ω) :
    ∃ ρ : E →+* Ω, (∀ m : M, ρ m = σ m) ∧ ∀ b : B, ρ b = τ b := by
  have hld := linearDisjoint_of_isGalois M B h
  have hT : IsField (M ⊗[F] B) := hld.isField_of_isAlgebraic (Or.inl inferInstance)
  letI : Field (M ⊗[F] B) := hT.toField
  let μ : M ⊗[F] B →ₐ[F] E := Algebra.TensorProduct.productMap M.val B.val
  let lam : M ⊗[F] B →ₐ[F] Ω := Algebra.TensorProduct.productMap σ τ
  letI : Algebra (M ⊗[F] B) E := μ.toRingHom.toAlgebra
  letI : Algebra (M ⊗[F] B) Ω := lam.toRingHom.toAlgebra
  have hμ : ∀ t, algebraMap (M ⊗[F] B) E t = μ t := fun t => rfl
  have hlam : ∀ t, algebraMap (M ⊗[F] B) Ω t = lam t := fun t => rfl
  have hincl : ∀ b : B, μ (1 ⊗ₜ b) = (b : E) := fun b => by
    simp [μ, Algebra.TensorProduct.productMap_apply_tmul]
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[F] M ⊗[F] B) := by
    intro b b' hb
    have := congrArg μ hb
    simp only [Algebra.TensorProduct.includeRight_apply, hincl] at this
    exact Subtype.ext this
  have : Algebra.IsAlgebraic (M ⊗[F] B) E := ⟨fun e => by
    obtain ⟨p, hp0, hpe⟩ := halg e
    refine ⟨p.map (Algebra.TensorProduct.includeRight : B →ₐ[F] M ⊗[F] B).toRingHom,
      (Polynomial.map_ne_zero_iff hinj).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap (M ⊗[F] B) E).comp
        (Algebra.TensorProduct.includeRight : B →ₐ[F] M ⊗[F] B).toRingHom = algebraMap B E := by
      ext b
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply, hμ, hincl]
      rfl
    rw [hc, ← Polynomial.aeval_def, hpe]⟩
  have : Module.IsTorsionFree (M ⊗[F] B) E :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (RingHom.injective _)
  have : Module.IsTorsionFree (M ⊗[F] B) Ω :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (RingHom.injective _)
  let ρ : E →ₐ[M ⊗[F] B] Ω := IsAlgClosed.lift
  refine ⟨ρ.toRingHom, fun m => ?_, fun b => ?_⟩
  · have h1 := ρ.commutes (m ⊗ₜ 1)
    rw [hμ, hlam] at h1
    simpa [μ, lam, Algebra.TensorProduct.productMap_apply_tmul] using h1
  · have h1 := ρ.commutes (1 ⊗ₜ b)
    rw [hμ, hlam] at h1
    simpa [μ, lam, Algebra.TensorProduct.productMap_apply_tmul] using h1

end Desingularization.NonarchimedeanAnalysis.LinearDisjointness

end LinearDisjointGalois

section PurelyInseparablePowers

open Polynomial IntermediateField
open scoped TensorProduct

namespace Desingularization.NonarchimedeanAnalysis.LinearDisjointness

theorem exists_isSeparable_pow_prime_pow {K A : Type*} [Field K] [Field A] [Algebra K A] (p : ℕ) [Fact p.Prime] [CharP K p]
    (e : A) (he : IsAlgebraic K e) : ∃ n : ℕ, IsSeparable K (e ^ p ^ n) := by
  have hf : Irreducible (minpoly K e) := minpoly.irreducible he.isIntegral
  obtain ⟨n, g, hg, hgf⟩ := exists_separable_of_irreducible p hf (Fact.out : p.Prime).ne_zero
  refine ⟨n, ?_⟩
  have hroot : Polynomial.aeval (e ^ p ^ n) g = 0 := by
    rw [← Polynomial.expand_aeval, hgf, minpoly.aeval]
  exact hg.of_dvd (minpoly.dvd K _ hroot)

theorem eq_of_pow_prime_pow_eq {S : Type*} [Field S] (p : ℕ) [Fact p.Prime] [CharP S p] (n : ℕ) {a b : S}
    (h : a ^ p ^ n = b ^ p ^ n) : a = b := by
  have : (a - b) ^ p ^ n = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero n (Fact.out : p.Prime).ne_zero) |>.mp this)

theorem exists_ringHom_extend_eq_on_isAlgebraic {C N E S : Type*} [Field C] [Field N] [Field E] [Field S] [IsAlgClosed E]
    [IsAlgClosed S] [Algebra C N] [Algebra N E] [Algebra.IsAlgebraic N E] (p : ℕ) [Fact p.Prime]
    [CharP C p] (f₁ : E →+* S) (τ₀ : N →+* S)
    (hsep : ∀ a : N, IsSeparable C a → f₁ (algebraMap N E a) = τ₀ a) :
    ∃ ρ : E →+* S, (∀ a : N, ρ (algebraMap N E a) = τ₀ a) ∧
      ∀ e : E, (letI := ((algebraMap N E).comp (algebraMap C N)).toAlgebra; IsAlgebraic C e) →
        ρ e = f₁ e := by
  let F := separableClosure C N
  letI : Algebra F S := (τ₀.comp (algebraMap F N)).toAlgebra
  let M := separableClosure F E
  let B := (IsScalarTower.toAlgHom F N E).fieldRange
  have hMB : M ⊓ B = ⊥ := by
    rw [eq_bot_iff]
    rintro e ⟨hM, ⟨a, rfl⟩⟩
    have h1 : IsSeparable F ((IsScalarTower.toAlgHom F N E) a) := mem_separableClosure_iff.mp hM
    have h2 : IsSeparable F a := IsSeparable.of_algHom F (IsScalarTower.toAlgHom F N E) h1
    have h3 : IsSeparable C a := IsSeparable.of_algebra_isSeparable_of_isSeparable C h2
    exact IntermediateField.mem_bot.mpr ⟨⟨a, mem_separableClosure_iff.mpr h3⟩, rfl⟩
  let eqv := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom F N E)
  let τA : N →ₐ[F] S := { τ₀ with commutes' := fun _ => rfl }
  let τ : B →ₐ[F] S := τA.comp eqv.symm.toAlgHom
  let σ : M →ₐ[F] S :=
    { f₁.comp (algebraMap M E) with
      commutes' := fun c => by
        show f₁ (algebraMap N E (algebraMap F N c)) = τ₀ (algebraMap F N c)
        exact hsep _ (mem_separableClosure_iff.mp c.2) }
  have halg : ∀ e : E, IsAlgebraic B e := by
    intro e
    obtain ⟨q, hq0, hqe⟩ := Algebra.IsAlgebraic.isAlgebraic (R := N) e
    let g : N →+* B := eqv.toRingEquiv.toRingHom
    refine ⟨q.map g, (Polynomial.map_ne_zero_iff g.injective).mpr hq0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap B E).comp g = algebraMap N E := by ext; rfl
    rw [hc, ← Polynomial.aeval_def, hqe]
  obtain ⟨ρ, hρM, hρB⟩ := exists_ringHom_extend_of_inf_eq_bot M B hMB halg σ τ
  refine ⟨ρ, fun a => ?_, fun e he => ?_⟩
  · have := hρB (eqv a)
    have e1 : ((eqv a : B) : E) = algebraMap N E a := rfl
    have e2 : τ (eqv a) = τ₀ a := by
      show τA (eqv.symm (eqv a)) = τ₀ a
      rw [AlgEquiv.symm_apply_apply]; rfl
    rw [e1, e2] at this
    exact this
  · letI : Algebra C E := ((algebraMap N E).comp (algebraMap C N)).toAlgebra
    have : IsScalarTower C F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hCharP : CharP E p := charP_of_injective_algebraMap (algebraMap C E).injective p
    have hCS : CharP S p := charP_of_injective_ringHom f₁.injective p
    obtain ⟨n, hn⟩ := exists_isSeparable_pow_prime_pow p e he
    have hnF : IsSeparable F (e ^ p ^ n) := IsSeparable.tower_top F hn
    have := hρM ⟨e ^ p ^ n, mem_separableClosure_iff.mpr hnF⟩
    have h2 : (σ ⟨e ^ p ^ n, mem_separableClosure_iff.mpr hnF⟩ : S) = f₁ e ^ p ^ n := by
      show f₁ (e ^ p ^ n) = _
      rw [map_pow]
    rw [h2] at this
    simp only [map_pow] at this
    exact eq_of_pow_prime_pow_eq p n this

end Desingularization.NonarchimedeanAnalysis.LinearDisjointness

end PurelyInseparablePowers
