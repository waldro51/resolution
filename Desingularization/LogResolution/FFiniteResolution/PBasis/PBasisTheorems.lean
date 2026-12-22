module

public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisComponents
public import Desingularization.LogResolution.FFiniteResolution.PBasis.UnitTransitionMatrix
public import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularLocalizationOfPBasisSubalgebra
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
public import Desingularization.LogResolution.FFiniteResolution.PBasis.SmallValuationMemPow
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PDegreeTranscendenceDegree
public import Desingularization.LogResolution.FFiniteResolution.PBasis.FormallySmoothOfPBasis
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisDifferentialDeterminant
public import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
public import Desingularization.LogResolution.FunctionFieldModels.CotangentRank
public import Desingularization.LogResolution.LogChartAlgebra.DimensionFormula
public import Mathlib.Algebra.Algebra.ZMod
public import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
public import Desingularization.LogResolution.FFiniteResolution.PBasis.LiftModPow
public import Desingularization.LogResolution.FFiniteResolution.PBasis.ReducedPolynomial

@[expose] public section

section InjectivityOfPIndependentImage

open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

theorem injectiveOfPIndependentImage {p : ℕ} [hp : Fact p.Prime] : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.InjectiveOfPIndependentImage.{u} p := by
  intro S F _ _ _ _ _ _ ι _ _ t ψ ht hind
  set K : Ideal S := RingHom.ker ψ with hK
  have hKtop : K ≠ ⊤ := by
    intro h
    have : (1 : S) ∈ K := h ▸ Submodule.mem_top
    simp [hK, RingHom.mem_ker] at this
  have hKle : K ≤ K * K := by
    intro a ha
    obtain ⟨c, hc, -⟩ := ht a
    have h0 : ∑ I, pMonomial p (ψ ∘ t) I * (ψ (c I)) ^ p = 0 := by
      have : ψ a = 0 := ha
      rw [hc, map_sum] at this
      simpa [pMonomial, map_prod, map_mul, map_pow] using this
    have hcK : ∀ I, c I ∈ K := fun I => hind (fun J => ψ (c J)) h0 I
    rw [hc]
    refine Ideal.sum_mem _ (fun I _ => Ideal.mul_mem_left _ _ ?_)
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_le).symm
    rw [hp1, pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_of_mem _ (hcK I) _
      (by have := hp.out.two_le; omega)) (hcK I)
  have hbot : K = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot K K (IsNoetherian.noetherian K) ?_ ?_
    · simpa [smul_eq_mul] using hKle
    · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      exact IsLocalRing.le_maximalIdeal hKtop
  rw [injective_iff_map_eq_zero]
  intro a ha
  have : a ∈ K := ha
  rw [hbot] at this
  simpa using this

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

end InjectivityOfPIndependentImage

section RegularityCriterionOfFormallySmooth

section KaehlerDifferentialRank

open IsLocalRing TensorProduct KaehlerDifferential Module

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

namespace KaehlerDifferentialPBasis

variable (p : ℕ) [hp : Fact p.Prime]

theorem kerCotangentToTensor_injective_of_isPBasis (hFS : FormallySmoothOfPBasis.{u} p) (B : Type u) [CommRing B] [IsLocalRing B]
    [CharP (ResidueField B) p] [Algebra (ZMod p) B] {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → ResidueField B) (ht : IsPBasis p t) :
    Function.Injective (kerCotangentToTensor ℤ B (ResidueField B)) := by
  let _ : Algebra (ZMod p) (ResidueField B) := ZMod.algebra (ResidueField B) p
  have : IsScalarTower (ZMod p) B (ResidueField B) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [RingHom.ext_zmod (algebraMap (ZMod p) (ResidueField B))
        ((algebraMap B (ResidueField B)).comp (algebraMap (ZMod p) B))]
      rfl
  have : Algebra.FormallySmooth (ZMod p) (ResidueField B) := hFS (ResidueField B) t ht
  have hs : Function.Surjective (algebraMap B (ResidueField B)) := Ideal.Quotient.mk_surjective
  set f : B →ₐ[ZMod p] ResidueField B := IsScalarTower.toAlgHom (ZMod p) B (ResidueField B)
  have hsq : Function.Surjective f.kerSquareLift := by
    intro x
    obtain ⟨y, rfl⟩ := hs x
    exact ⟨Ideal.Quotient.mk _ y, f.kerSquareLift_mk y⟩
  have hnil : IsNilpotent (RingHom.ker f.kerSquareLift) := by
    refine ⟨2, ?_⟩
    have h1 := AlgHom.ker_kerSquareLift f
    have h2 : RingHom.ker f.kerSquareLift = RingHom.ker f.kerSquareLift.toRingHom := rfl
    rw [h2, h1, Ideal.cotangentIdeal_square, Ideal.zero_eq_bot]
  let g := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (ZMod p) (ResidueField B)) f.kerSquareLift
    hsq hnil
  have hg : f.kerSquareLift.comp g = AlgHom.id (ZMod p) (ResidueField B) :=
    Algebra.FormallySmooth.comp_liftOfSurjective _ _ _ _
  let g' : ResidueField B →ₐ[ℤ] B ⧸ RingHom.ker (algebraMap B (ResidueField B)) ^ 2 :=
    (g.toRingHom : ResidueField B →+* B ⧸ RingHom.ker (algebraMap B (ResidueField B)) ^ 2).toIntAlgHom
  have hg' : (IsScalarTower.toAlgHom ℤ B (ResidueField B)).kerSquareLift.comp g' =
      AlgHom.id ℤ (ResidueField B) := by
    ext x
    have hx := AlgHom.congr_fun hg x
    rw [AlgHom.comp_apply, AlgHom.id_apply] at hx
    exact hx
  obtain ⟨l, hl⟩ := (retractionKerCotangentToTensorEquivSection (R := ℤ) hs).symm ⟨g', hg'⟩
  exact Function.LeftInverse.injective (g := l) (fun x => by
    have := LinearMap.congr_fun hl x
    rwa [LinearMap.comp_apply, LinearMap.id_apply] at this)

theorem finrank_residueField_tensor_kaehlerDifferential (hFS : FormallySmoothOfPBasis.{u} p) (B : Type u) [CommRing B] [IsLocalRing B]
    [CharP (ResidueField B) p] [Algebra (ZMod p) B] {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → ResidueField B) (ht : IsPBasis p t) [Module.Finite B Ω[B⁄ℤ]] :
    finrank (ResidueField B) (ResidueField B ⊗[B] Ω[B⁄ℤ]) =
      finrank (ResidueField B) (CotangentSpace B) + finrank (ResidueField B) Ω[ResidueField B⁄ℤ] :=
  Desingularization.LogResolution.SchemeModels.IsOpenRegularLocus.finrank_eq_finrank_cotangentSpace_add_of_eq_maximalIdeal _ (Desingularization.LogResolution.SchemeModels.IsOpenRegularLocus.ker_algebraMap_residueField B) (kerCotangentToTensor ℤ B (ResidueField B))
    (mapBaseChange ℤ B (ResidueField B)) (kerCotangentToTensor_injective_of_isPBasis p hFS B t ht)
    (exact_kerCotangentToTensor_mapBaseChange ℤ B _ (Desingularization.LogResolution.SchemeModels.IsOpenRegularLocus.algebraMap_residueField_surjective B))
    (mapBaseChange_surjective ℤ B _ (Desingularization.LogResolution.SchemeModels.IsOpenRegularLocus.algebraMap_residueField_surjective B))

omit hp in
theorem finrank_kaehlerDifferential_of_hasPDegree [Fact p.Prime] (K : Type u) [CommRing K] [CharP K p] [Nontrivial K] (n : ℕ)
    (h : HasPDegree p K n) : finrank K Ω[K⁄ℤ] = n ∧ Module.Finite K Ω[K⁄ℤ] := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨b, -⟩ := kaehlerBasisOfPBasis p K t ht
  exact ⟨by rw [Module.finrank_eq_card_basis b, Fintype.card_fin], Module.Finite.of_basis b⟩

theorem finite_kaehlerDifferential_of_hasPDegree (k A : Type u) [Field k] [CharP k p] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (e : ℕ) (hk : HasPDegree p k e) : Module.Finite A Ω[A⁄ℤ] := by
  have : Module.Finite k Ω[k⁄ℤ] := (finrank_kaehlerDifferential_of_hasPDegree p k e hk).2
  exact Module.Finite.of_exact (KaehlerDifferential.exact_mapBaseChange_map ℤ k A)
    (KaehlerDifferential.map_surjective ℤ k A)

omit hp in
theorem finite_kaehlerDifferential_of_isLocalization (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] (M : Submonoid A)
    [IsLocalization M B] [Module.Finite A Ω[A⁄ℤ]] : Module.Finite B Ω[B⁄ℤ] := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := B) M
  exact Module.Finite.equiv (tensorKaehlerEquivOfFormallyEtale ℤ A B)

omit hp in
theorem exists_generators_iff_finrank_residueField_tensor_le {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing B] [Algebra A B] (q : Ideal A) [q.IsPrime]
    [IsLocalization.AtPrime B q] {MA MB : Type u} [AddCommGroup MA] [Module A MA] [AddCommGroup MB] [Module A MB]
    [Module B MB] [IsScalarTower A B MB] [Module.Finite A MA] [Module.Finite B MB] (f : MA →ₗ[A] MB)
    [IsLocalizedModule q.primeCompl f] (D : ℕ) :
    (∃ (s : A) (g : Fin D → MA), s ∉ q ∧ ∀ ω : MA, s • ω ∈ Submodule.span A (Set.range g)) ↔
      finrank (ResidueField B) (ResidueField B ⊗[B] MB) ≤ D := by
  constructor
  · rintro ⟨s, g, hs, hg⟩
    have hspan : Submodule.span B (Set.range (f ∘ g)) = ⊤ := by
      rw [Set.range_comp, ← Submodule.localized'_span B q.primeCompl f, eq_top_iff]
      rintro y -
      obtain ⟨⟨ω, t⟩, rfl⟩ := IsLocalizedModule.mk'_surjective q.primeCompl f y
      refine (Submodule.mem_localized' _ _ _ _ _).mpr ⟨s • ω, hg ω, ⟨s, hs⟩ * t, ?_⟩
      have := IsLocalizedModule.mk'_cancel_left f ω (⟨s, hs⟩ : q.primeCompl) t
      rw [Submonoid.smul_def] at this
      exact this
    have htop : Submodule.span (ResidueField B)
        (Set.range ((TensorProduct.mk B (ResidueField B) MB 1) ∘ f ∘ g)) = ⊤ := by
      have h1 := (IsLocalRing.map_tensorProduct_mk_eq_top (N := Submodule.span B (Set.range (f ∘ g)))).mpr hspan
      rw [Submodule.map_span, ← Set.range_comp] at h1
      rw [← Submodule.restrictScalars_eq_top_iff B, eq_top_iff, ← h1]
      exact Submodule.span_le_restrictScalars B (ResidueField B) _
    have := finrank_range_le_card (R := ResidueField B) ((TensorProduct.mk B (ResidueField B) MB 1) ∘ f ∘ g)
    unfold Set.finrank at this
    rwa [htop, finrank_top, Fintype.card_fin] at this
  · intro hle
    set r := finrank (ResidueField B) (ResidueField B ⊗[B] MB) with hr
    let b := Module.finBasis (ResidueField B) (ResidueField B ⊗[B] MB)
    have hsurj : Function.Surjective (TensorProduct.mk B (ResidueField B) MB 1) :=
      TensorProduct.mk_surjective B MB (ResidueField B) Ideal.Quotient.mk_surjective
    choose x hx using fun i => hsurj (b i)
    have hsp : Submodule.span B (Set.range x) = ⊤ :=
      IsLocalRing.span_eq_top_of_tmul_eq_basis (R := B) x b (fun i => hx i)
    choose ms hms using fun i => IsLocalizedModule.mk'_surjective q.primeCompl f (x i)
    let g : Fin D → MA := fun j => if h : (j : ℕ) < r then (ms ⟨j, h⟩).1 else 0
    have hloc : (Submodule.span A (Set.range g)).localized' B q.primeCompl f = ⊤ := by
      rw [eq_top_iff, ← hsp, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine (Submodule.mem_localized' _ _ _ _ _).mpr ⟨(ms i).1, ?_, (ms i).2, hms i⟩
      refine Submodule.subset_span ⟨⟨i, lt_of_lt_of_le i.2 hle⟩, ?_⟩
      have hi : (i : ℕ) < r := i.2
      simp [g, hi]
    obtain ⟨n, y, hy⟩ := Module.Finite.exists_fin (R := A) (M := MA)
    have hu : ∀ k, ∃ u : A, u ∉ q ∧ u • y k ∈ Submodule.span A (Set.range g) := fun k => by
      have hk : f (y k) ∈ (Submodule.span A (Set.range g)).localized' B q.primeCompl f := by
        rw [hloc]; exact Submodule.mem_top
      obtain ⟨m, hm, s, hsm⟩ := (Submodule.mem_localized' _ _ _ _ _).mp hk
      rw [← IsLocalizedModule.mk'_one q.primeCompl f (y k), IsLocalizedModule.mk'_eq_mk'_iff] at hsm
      obtain ⟨c, hc⟩ := hsm
      refine ⟨(c * s : q.primeCompl), (c * s : q.primeCompl).2, ?_⟩
      have : ((c * s : q.primeCompl) : A) • y k = (c : A) • m := by
        rw [one_smul] at hc
        rw [Submonoid.coe_mul, mul_smul, ← Submonoid.smul_def, ← Submonoid.smul_def, hc, Submonoid.smul_def]
      rw [this]
      exact Submodule.smul_mem _ _ hm
    choose u hu1 hu2 using hu
    refine ⟨∏ k, u k, g, ?_, ?_⟩
    · rw [Ideal.IsPrime.prod_mem_iff]
      rintro ⟨k, -, hk⟩
      exact hu1 k hk
    · intro ω
      have hω : ω ∈ Submodule.span A (Set.range y) := by rw [hy]; exact Submodule.mem_top
      induction hω using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), mul_smul]
        exact Submodule.smul_mem _ _ (hu2 k)
      | zero => rw [smul_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
      | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx

theorem dimensionFormula (k : Type u) [Field k] : Desingularization.LogResolution.BirationalAlgebra.LogCharts.DimensionFormula k := by
  intro A _ _ _ _ n hn q hq
  obtain ⟨s, hsd, hst⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.exists_ringKrullDim_eq_and_trdeg_eq k A
  obtain ⟨e, hed, het⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.exists_ringKrullDim_eq_and_trdeg_eq k (A ⧸ q)
  rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing, hst] at hn
  have hsn : s = n := by exact_mod_cast hn
  have key := Desingularization.LogResolution.BirationalAlgebra.LogCharts.DimensionFormula.height_add_ringKrullDim_quotient k s A hsd q
  rw [hed] at key
  have key' : q.height + (e : ℕ∞) = (s : ℕ∞) := by exact_mod_cast key
  have hne : q.height ≠ ⊤ := by
    intro h
    rw [h, top_add] at key'
    exact ENat.top_ne_natCast s key'
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hh] at key'
  have hsum : h + e = s := by exact_mod_cast key'
  exact ⟨h, e, hh.symm, by rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing, het], by omega⟩

end KaehlerDifferentialPBasis

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

end KaehlerDifferentialRank

section RegularityCriterionOfFormallySmooth

open IsLocalRing TensorProduct KaehlerDifferential Module

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

variable (p : ℕ) [hp : Fact p.Prime]

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis

namespace KaehlerDifferentialPBasis

omit hp in
theorem finite_kaehlerDifferential_int_of_isLocalization (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [iA : Algebra ℤ A]
    [iB : Algebra ℤ B] (M : Submonoid A) [IsLocalization M B] [Module.Finite A Ω[A⁄ℤ]] :
    Module.Finite B Ω[B⁄ℤ] := by
  obtain rfl : iA = Ring.toIntAlgebra A := Subsingleton.elim _ _
  obtain rfl : iB = Ring.toIntAlgebra B := Subsingleton.elim _ _
  exact finite_kaehlerDifferential_of_isLocalization A B M

omit hp in
theorem finite_kaehlerDifferential_of_finiteType_of_hasPDegree (k A : Type u) [Field k] [CharP k p] [Fact p.Prime] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [iA : Algebra ℤ A] (e : ℕ) (hk : HasPDegree p k e) : Module.Finite A Ω[A⁄ℤ] := by
  obtain rfl : iA = Ring.toIntAlgebra A := Subsingleton.elim _ _
  exact finite_kaehlerDifferential_of_hasPDegree p k A e hk

omit hp in
theorem finrank_kaehlerDifferential_int_of_hasPDegree [Fact p.Prime] (K : Type u) [CommRing K] [CharP K p] [Nontrivial K]
    [iK : Algebra ℤ K] (n : ℕ) (h : HasPDegree p K n) : finrank K Ω[K⁄ℤ] = n := by
  obtain rfl : iK = Ring.toIntAlgebra K := Subsingleton.elim _ _
  exact (finrank_kaehlerDifferential_of_hasPDegree p K n h).1

theorem finrank_residueField_tensor_kaehler_eq_cotangentSpace_add (hFS : FormallySmoothOfPBasis.{u} p) (B : Type u) [CommRing B] [IsLocalRing B]
    [CharP (ResidueField B) p] [Algebra (ZMod p) B] [iB : Algebra ℤ B] [iκ : Algebra ℤ (ResidueField B)]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → ResidueField B) (ht : IsPBasis p t) [Module.Finite B Ω[B⁄ℤ]] :
    finrank (ResidueField B) (ResidueField B ⊗[B] Ω[B⁄ℤ]) =
      finrank (ResidueField B) (CotangentSpace B) + finrank (ResidueField B) Ω[ResidueField B⁄ℤ] := by
  obtain rfl : iB = Ring.toIntAlgebra B := Subsingleton.elim _ _
  obtain rfl : iκ = Ring.toIntAlgebra (ResidueField B) := Subsingleton.elim _ _
  exact finrank_residueField_tensor_kaehlerDifferential p hFS B t ht

end KaehlerDifferentialPBasis

theorem regularIffKaehlerLocallyGenerated_of_formallySmoothOfPBasis (hFS : FormallySmoothOfPBasis.{u} p) (hFP : HasUniquePDegreeOfFrobeniusFinite.{u} p) (hFg : PDegreeAddTrdeg.{u} p) :
    RegularIffKaehlerLocallyGenerated.{u} p := by
  intro k A _ _ _ _ _ _ _ hk D hD q
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨⟨e, he⟩, -⟩ := hFP k hk
  let B := Localization.AtPrime q.asIdeal
  let K := FractionRing A
  have : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP (ResidueField B) p :=
    charP_of_injective_algebraMap (algebraMap k (ResidueField B)).injective p
  let _ : Algebra (ZMod p) B := ZMod.algebra B p
  have : Module.Finite A Ω[A⁄ℤ] := finite_kaehlerDifferential_of_finiteType_of_hasPDegree p k A e he
  have : Module.Finite B Ω[B⁄ℤ] := finite_kaehlerDifferential_int_of_isLocalization A B q.asIdeal.primeCompl
  obtain ⟨n, -, hn⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.exists_ringKrullDim_eq_and_trdeg_eq k A
  have hnK : Algebra.trdeg k K = n := by rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing, hn]
  obtain ⟨h, d, hh, hd, hhd⟩ := dimensionFormula k A n hnK q.asIdeal inferInstance
  have : Algebra.EssFiniteType k (ResidueField B) :=
    inferInstanceAs (Algebra.EssFiniteType k (B ⧸ maximalIdeal B))
  have hκd : Algebra.trdeg k (ResidueField B) = d := by
    have h2 := ((FractionRing.algEquiv (A ⧸ q.asIdeal) q.asIdeal.ResidueField).restrictScalars k).trdeg_eq
    rw [← hd]; exact h2.symm
  have hK : HasPDegree p K (e + n) := hFg k K e n he hnK
  have hDn : D = e + n := by
    rw [← finrank_kaehlerDifferential_int_of_hasPDegree p K D hD, finrank_kaehlerDifferential_int_of_hasPDegree p K (e + n) hK]
  obtain ⟨tκ, htκ⟩ := hFg k (ResidueField B) e d he hκd
  have hfib := finrank_residueField_tensor_kaehler_eq_cotangentSpace_add p hFS B tκ htκ
  rw [finrank_kaehlerDifferential_int_of_hasPDegree p (ResidueField B) (e + d) ⟨tκ, htκ⟩] at hfib
  have hdim : ringKrullDim B = (h : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal B, hh]; rfl
  have hge : h ≤ finrank (ResidueField B) (CotangentSpace B) := by
    have h1 := ringKrullDim_le_spanFinrank_maximalIdeal B
    rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, hdim] at h1
    exact_mod_cast h1
  rw [exists_generators_iff_finrank_residueField_tensor_le (B := B) q.asIdeal (KaehlerDifferential.map ℤ ℤ A B) D, IsRegularLocalRing.iff_finrank_cotangentSpace,
    hdim, hfib, hDn]
  constructor
  · intro hc
    have : finrank (ResidueField B) (CotangentSpace B) = h := by exact_mod_cast hc
    omega
  · intro hle
    have : finrank (ResidueField B) (CotangentSpace B) = h := by omega
    rw [this]

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

end RegularityCriterionOfFormallySmooth

end RegularityCriterionOfFormallySmooth

section RegularityCriterion

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

variable (p : ℕ) [Fact p.Prime]

theorem regularIffKaehlerLocallyGenerated_of_pDegreeAddTrdeg (hFg : PDegreeAddTrdeg.{u} p) : RegularIffKaehlerLocallyGenerated.{u} p :=
  regularIffKaehlerLocallyGenerated_of_formallySmoothOfPBasis p (formallySmoothOfPBasis p) (hasUniquePDegreeOfFrobeniusFinite p) hFg

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

end RegularityCriterion

section ValuationCloseRingHom

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.LiftModPowConductor
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

universe u

variable (p : ℕ) [Fact p.Prime]

theorem ringHomEqOfValuationCloseConductor : RingHomEqOfValuationCloseConductor.{u} p := by
  intro A Ω _ _ _ _ _ ι _ _ τ j hj w φ ψ δ hφ hψ hτ hδ hW
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have key : ∀ B : NNReal, (∀ a, w (φ a - ψ a) ≤ B) → ∀ a, w (φ j) ^ p * w (φ a - ψ a) ≤ B ^ p := by
    intro B hB a
    obtain ⟨b, hb⟩ := hj a
    have e2 : φ (j ^ p * a) - ψ (j ^ p * a) = ∑ I, φ (pMonomial p τ I) * (φ (b I) - ψ (b I)) ^ p := by
      rw [hb, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      have : ψ (pMonomial p τ I) = φ (pMonomial p τ I) := by simp [pMonomial, map_prod, map_pow, hτ]
      rw [sub_pow_char, map_mul, map_mul, map_pow, map_pow, this]; ring
    have e1 : φ j ^ p * (φ a - ψ a) = (φ (j ^ p * a) - ψ (j ^ p * a)) - (φ j - ψ j) ^ p * ψ a := by
      rw [sub_pow_char, map_mul, map_mul, map_pow, map_pow]; ring
    rw [← map_pow, ← map_mul, e1, e2]
    apply Valuation.map_sub_le
    · apply Valuation.map_sum_le
      intro I _
      rw [map_mul, map_pow]
      calc w (φ (pMonomial p τ I)) * w (φ (b I) - ψ (b I)) ^ p ≤ 1 * B ^ p :=
            mul_le_mul' (hφ _) (pow_le_pow_left₀ zero_le (hB _) _)
        _ = B ^ p := one_mul _
    · rw [map_mul, map_pow]
      calc w (φ j - ψ j) ^ p * w (ψ a) ≤ B ^ p * 1 :=
            mul_le_mul' (pow_le_pow_left₀ zero_le (hB _) _) (hψ _)
        _ = B ^ p := mul_one _
  set W := w (φ j) ^ p with hWdef
  have hW0 : 0 < W := lt_of_le_of_lt zero_le hW
  set r := δ ^ (p - 1) / W with hr
  have hr1 : r < 1 := by rw [hr, div_lt_one hW0]; exact hW
  have bound : ∀ n : ℕ, ∀ a, w (φ a - ψ a) ≤ δ * r ^ n := by
    intro n
    induction n with
    | zero => simpa using hδ
    | succ n ih =>
      intro a
      have hBd : δ * r ^ n ≤ δ :=
        mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hr1.le)
      have h1 := key _ ih a
      have h2 : (δ * r ^ n) ^ p ≤ (δ * r ^ n) * δ ^ (p - 1) := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
        exact mul_le_mul_right (pow_le_pow_left₀ zero_le hBd _) _
      have h3 : w (φ a - ψ a) * W ≤ (δ * r ^ n) * δ ^ (p - 1) := by
        rw [mul_comm]; exact h1.trans h2
      have h4 : w (φ a - ψ a) ≤ (δ * r ^ n) * δ ^ (p - 1) / W := (le_div_iff₀ hW0).2 h3
      calc w (φ a - ψ a) ≤ (δ * r ^ n) * δ ^ (p - 1) / W := h4
        _ = δ * r ^ (n + 1) := by rw [hr, pow_succ, mul_div_assoc, mul_assoc]
  ext a
  by_contra hne
  have hx : 0 < w (φ a - ψ a) := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact sub_ne_zero.2 hne
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hx (add_pos_of_nonneg_of_pos (zero_le (a := δ)) one_pos)) hr1
  have h5 : (δ + 1) * r ^ n < w (φ a - ψ a) := by
    rw [lt_div_iff₀ (add_pos_of_nonneg_of_pos (zero_le (a := δ)) one_pos)] at hn
    rw [mul_comm]; exact hn
  have h6 : δ * r ^ n ≤ (δ + 1) * r ^ n := mul_le_mul_left (le_add_of_nonneg_right zero_le) _
  exact absurd (bound n a) (not_le.2 (lt_of_le_of_lt h6 h5))

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.LiftModPowConductor

end ValuationCloseRingHom

section PBasisConductor

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.LiftModPowConductor
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness MvPolynomial

universe u

section
variable (p : ℕ) [hpF : Fact p.Prime]

noncomputable def frobeniusEvalHom {A : Type u} [CommRing A] [CharP A p] {ι : Type} (τ : ι → A) : MvPolynomial ι A →+* A :=
  eval₂Hom (frobenius A p) τ

theorem mem_frobeniusEvalHom_range_iff {A : Type u} [CommRing A] [CharP A p] {ι : Type} [Fintype ι] [DecidableEq ι]
    (τ : ι → A) (x : A) : x ∈ (frobeniusEvalHom p τ).range ↔ ∃ b : (ι → Fin p) → A, x = ∑ I, pMonomial p τ I * b I ^ p := by
  have hp0 : 0 < p := hpF.out.pos
  constructor
  · rintro ⟨P, rfl⟩
    obtain ⟨a, ha⟩ := exists_sub_reducedPoly_mem_pthPowerRelationsIdeal p hp0 τ P
    have hJ : pthPowerRelationsIdeal p τ ≤ RingHom.ker (frobeniusEvalHom p τ) := by
      rw [pthPowerRelationsIdeal, Ideal.span_le]; rintro _ ⟨i, rfl⟩
      simp [frobeniusEvalHom, frobenius_def, RingHom.mem_ker]
    have := hJ ha
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at this
    refine ⟨a, ?_⟩
    rw [this, frobeniusEvalHom, eval₂Hom_reducedPoly]; simp [pMonomial, frobenius_def]
  · rintro ⟨b, rfl⟩
    refine ⟨reducedPoly p b, ?_⟩
    rw [frobeniusEvalHom, eval₂Hom_reducedPoly]; simp [pMonomial, frobenius_def]

theorem exists_ne_zero_pow_mul_mem_range_frobeniusEvalHom (k A : Type u) [Field k] [CharP k p] [CommRing A] [IsDomain A] [CharP A p] [Algebra k A]
    [hft : Algebra.FiniteType k A] (hk : IsFrobeniusFinite p k) {ι : Type} [Fintype ι] [DecidableEq ι] (τ : ι → A)
    (hτ : IsPBasis p (algebraMap A (FractionRing A) ∘ τ)) :
    ∃ j : A, j ≠ 0 ∧ ∀ a : A, j ^ p * a ∈ (frobeniusEvalHom p τ).range := by
  classical
  set B := (frobeniusEvalHom p τ).range with hB
  have hpowB : ∀ y : A, y ^ p ∈ B := fun y => ⟨MvPolynomial.C y, by simp [frobeniusEvalHom, frobenius_def]⟩
  have den : ∀ a : A, ∃ v : A, v ≠ 0 ∧ v ^ p * a ∈ B := by
    intro a
    obtain ⟨c, hc, -⟩ := hτ (algebraMap A (FractionRing A) a)
    obtain ⟨⟨v, hv⟩, hint⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) Finset.univ c
    choose w hw using fun I => RingHom.mem_rangeS.1 (hint I (Finset.mem_univ I))
    refine ⟨v, nonZeroDivisors.ne_zero hv, ?_⟩
    rw [hB, mem_frobeniusEvalHom_range_iff]
    refine ⟨w, IsFractionRing.injective A (FractionRing A) ?_⟩
    rw [map_mul, map_pow, hc, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_mul, map_pow, hw, Algebra.smul_def]
    simp only [pMonomial, map_prod, map_pow, Function.comp_apply]
    ring
  have denS : ∀ S : Finset A, ∃ d : A, d ≠ 0 ∧ ∀ z ∈ S, d ^ p * z ∈ B := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, by simp⟩
    | insert z S hz ih =>
      obtain ⟨d, hd, hdS⟩ := ih
      obtain ⟨v, hv, hvz⟩ := den z
      refine ⟨d * v, mul_ne_zero hd hv, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · rw [mul_pow, mul_assoc]; exact B.mul_mem (hpowB d) hvz
      · rw [mul_pow, mul_comm (d ^ p), mul_assoc]; exact B.mul_mem (hpowB v) (hdS x hx)
  have kfin : ∃ T : Finset k, ∀ κ : k, ∃ f : k → k, κ = ∑ t ∈ T, f t ^ p * t := by
    let alg : Algebra k k := (frobenius k p).toAlgebra
    let mod : Module k k := alg.toModule
    have hfin : Module.Finite k k := hk
    obtain ⟨T, hT⟩ := hfin.fg_top
    refine ⟨T, fun κ => ?_⟩
    have hκ : κ ∈ Submodule.span k (T : Set k) := by rw [hT]; trivial
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hκ
    refine ⟨f, ?_⟩
    rw [← hf]; refine Finset.sum_congr rfl fun t _ => ?_
    show frobenius k p (f t) * t = _
    rw [frobenius_def]
  obtain ⟨T, hT⟩ := kfin
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hft
  let x : Fin n → A := fun l => φ (X l)
  obtain ⟨d, hd, hdS⟩ := denS (Finset.univ.image x ∪ T.image (algebraMap k A))
  let G : ℕ → A → Prop := fun m a => (d ^ m) ^ p * a ∈ B
  have G_add : ∀ m a b, G m a → G m b → G m (a + b) := fun m a b ha hb => by
    simp only [G, mul_add]; exact B.add_mem ha hb
  have G_zero : ∀ m, G m 0 := fun m => by simp only [G, mul_zero]; exact B.zero_mem
  have G_mul : ∀ m m' a b, G m a → G m' b → G (m + m') (a * b) := fun m m' a b ha hb => by
    simp only [G]
    rw [show (d ^ (m + m')) ^ p * (a * b) = ((d ^ m) ^ p * a) * ((d ^ m') ^ p * b) by ring]
    exact B.mul_mem ha hb
  have G_mono : ∀ m m' a, m ≤ m' → G m a → G m' a := fun m m' a h ha => by
    simp only [G]
    rw [show (d ^ m') ^ p * a = (d ^ (m' - m)) ^ p * ((d ^ m) ^ p * a) by
      rw [← mul_assoc, ← mul_pow, ← pow_add, Nat.sub_add_cancel h]]
    exact B.mul_mem (hpowB _) ha
  have G_p : ∀ y : A, G 0 (y ^ p) := fun y => by simp only [G, pow_zero, one_pow, one_mul]; exact hpowB y
  have G_pow : ∀ m a e, G m a → G (m * e) (a ^ e) := fun m a e ha => by
    simp only [G]
    rw [show (d ^ (m * e)) ^ p * a ^ e = ((d ^ m) ^ p * a) ^ e by ring]
    exact B.pow_mem ha e
  have G_prod : ∀ (m : ℕ) (s : Finset (Fin n)) (f : Fin n → A), (∀ l, G m (f l)) → G (m * s.card) (∏ l ∈ s, f l) := by
    intro m s f hf
    induction s using Finset.induction_on with
    | empty => simp only [Finset.card_empty, mul_zero, Finset.prod_empty]; simpa [G] using B.one_mem
    | insert z s hz ih =>
      rw [Finset.prod_insert hz, Finset.card_insert_of_notMem hz,
        show m * (s.card + 1) = m + m * s.card by ring]
      exact G_mul _ _ _ _ (hf z) ih
  have gx : ∀ l, G 1 (x l) := fun l => by
    simp only [G, pow_one]
    exact hdS _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
  have gk : ∀ κ : k, G 1 (algebraMap k A κ) := by
    intro κ
    obtain ⟨f, hf⟩ := hT κ
    rw [hf, map_sum]
    refine Finset.sum_induction _ (G 1) (G_add 1) (G_zero 1) fun t ht => ?_
    rw [map_mul, map_pow]
    have h1 : G 1 (algebraMap k A t) := by
      simp only [G, pow_one]
      exact hdS _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht))
    have := G_mul 0 1 _ _ (G_p (algebraMap k A (f t))) h1
    simpa using this
  set N := 1 + (p - 1) * n with hN
  have hmon : ∀ (u : Fin n →₀ ℕ) (κ : k), G N (φ (monomial u κ)) := by
    intro u κ
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_mul, map_prod,
      ← MvPolynomial.algebraMap_eq, φ.commutes]
    have hfac : ∀ l, G (p - 1) (φ (X l ^ u l)) := by
      intro l
      rw [map_pow, show u l = u l % p + p * (u l / p) from (Nat.mod_add_div _ _).symm, pow_add, pow_mul,
        ← pow_mul, mul_comm p, pow_mul]
      have h1 : G (1 * (u l % p)) (x l ^ (u l % p)) := G_pow 1 _ _ (gx l)
      have h2 := G_mul _ 0 _ _ h1 (G_p (x l ^ (u l / p)))
      refine G_mono _ _ _ ?_ h2
      have := Nat.mod_lt (u l) hpF.out.pos
      omega
    have hprod := G_prod (p - 1) Finset.univ _ hfac
    rw [Finset.card_univ, Fintype.card_fin] at hprod
    have := G_mul 1 ((p - 1) * n) _ _ (gk κ) hprod
    exact this
  have hall : ∀ P : MvPolynomial (Fin n) k, G N (φ P) := by
    intro P
    induction P using MvPolynomial.induction_on' with
    | monomial u κ => exact hmon u κ
    | add P Q hP hQ => rw [map_add]; exact G_add _ _ _ hP hQ
  refine ⟨d ^ N, pow_ne_zero _ hd, fun a => ?_⟩
  obtain ⟨P, rfl⟩ := hφ a
  exact hall P

end

section
variable (p : ℕ) [hpF : Fact p.Prime]

theorem existsConductorPBasisLocalization : ExistsConductorPBasisLocalization.{u} p := by
  intro k A _ _ _ _ _ _ _ hk ι _ _ τ hτ
  obtain ⟨j, hj0, hjB⟩ := exists_ne_zero_pow_mul_mem_range_frobeniusEvalHom p k A hk τ hτ
  refine ⟨j, hj0, fun a => (mem_frobeniusEvalHom_range_iff p τ _).1 (hjB a), ?_⟩
  set L := Localization.Away j
  set K := FractionRing A
  set ρ := algebraMap A L with hρ
  have hpw : Submonoid.powers j ≤ nonZeroDivisors A := powers_le_nonZeroDivisors_of_noZeroDivisors hj0
  have hg : ∀ y : Submonoid.powers j, IsUnit (algebraMap A K y) := fun y =>
    IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective A K)).2 (nonZeroDivisors.ne_zero (hpw y.2)))
  let σ : L →+* K := IsLocalization.lift (M := Submonoid.powers j) hg
  have hσρ : ∀ a, σ (ρ a) = algebraMap A K a := fun a => IsLocalization.lift_eq hg a
  have hσinj : Function.Injective σ := by
    refine (IsLocalization.lift_injective_iff hg).2 fun x y => ?_
    constructor
    · intro h; rw [IsLocalization.injective L hpw h]
    · intro h; rw [IsFractionRing.injective A K h]
  obtain ⟨w, hw⟩ := IsLocalization.Away.algebraMap_isUnit (S := L) j
  have hWW : (w : L) * ↑w⁻¹ = 1 := w.mul_inv
  intro x
  obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.mk'_surjective (Submonoid.powers j) x
  obtain ⟨n, hn⟩ := s.2
  have hxa : ρ a = x * (w : L) ^ n := by
    have := IsLocalization.mk'_spec L a s
    simp only at hx
    rw [hx, ← hn] at this
    rw [← this, map_pow, ← hw]
  have hp : 2 ≤ p := hpF.out.two_le
  set e := p * (n + 1) - n - p with he
  have hen : p + n + e = p * (n + 1) := by
    have : n ≤ p * n := Nat.le_mul_of_pos_left n (by omega)
    have h2 : p * (n + 1) = p * n + p := by ring
    omega
  obtain ⟨b, hb⟩ := (mem_frobeniusEvalHom_range_iff p τ _).1 (hjB (a * j ^ e))
  have key : ρ (j ^ p * (a * j ^ e)) = x * (w : L) ^ (p * (n + 1)) := by
    rw [map_mul, map_mul, map_pow, map_pow, hxa, ← hw, ← hen]; ring
  let c : (ι → Fin p) → L := fun I => ρ (b I) * (↑w⁻¹ : L) ^ (n + 1)
  have hexist : x = ∑ I, pMonomial p (ρ ∘ τ) I * c I ^ p := by
    have hs : ∑ I, pMonomial p (ρ ∘ τ) I * c I ^ p =
        (↑w⁻¹ : L) ^ (p * (n + 1)) * ρ (∑ I, pMonomial p τ I * b I ^ p) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      simp only [c, pMonomial, map_mul, map_pow, map_prod, Function.comp_apply]
      ring
    rw [hs, ← hb, key]
    calc x = x * ((w : L) * ↑w⁻¹) ^ (p * (n + 1)) := by rw [hWW, one_pow, mul_one]
      _ = _ := by ring
  have hσsum : ∀ c' : (ι → Fin p) → L, σ (∑ I, pMonomial p (ρ ∘ τ) I * c' I ^ p) =
      ∑ I, pMonomial p (algebraMap A K ∘ τ) I * σ (c' I) ^ p := by
    intro c'
    rw [map_sum]; refine Finset.sum_congr rfl fun I _ => ?_
    simp only [pMonomial, map_mul, map_pow, map_prod, Function.comp_apply, hσρ]
  refine ⟨c, hexist, fun c' hc' => ?_⟩
  have h1 : σ x = ∑ I, pMonomial p (algebraMap A K ∘ τ) I * (fun I => σ (c' I)) I ^ p := by
    rw [hc', hσsum]
  have h2 : σ x = ∑ I, pMonomial p (algebraMap A K ∘ τ) I * (fun I => σ (c I)) I ^ p := by
    conv_lhs => rw [hexist]
    rw [hσsum]
  have := (hτ (σ x)).unique h1 h2
  funext I
  exact hσinj (congrFun this I)

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.LiftModPowConductor

end PBasisConductor

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties

universe u

variable (p : ℕ) [Fact p.Prime]

theorem injectiveOfPIndependentImage : InjectiveOfPIndependentImage.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.injectiveOfPIndependentImage (p := p)

theorem existsFGPBasisSubalgebraBetween : ExistsFGPBasisSubalgebraBetween.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.existsFGPBasisSubalgebraBetween (p := p)

theorem isPBasisOfUnitTransitionMatrix : IsPBasisOfUnitTransitionMatrix.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.isPBasisOfUnitTransitionMatrix (p := p)

theorem regularLocalizationOfPBasisSubalgebra : RegularLocalizationOfPBasisSubalgebra.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.regularLocalizationOfPBasisSubalgebra (p := p)

theorem isPBasisRegularParamsAppendResidueLift : IsPBasisRegularParamsAppendResidueLift.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence.isPBasisRegularParamsAppendResidueLift (p := p)

theorem isPBasisFractionRing : IsPBasisFractionRing.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence.isPBasisFractionRing (p := p)

theorem smallValuationMemPowOfRegularModel : SmallValuationMemPowOfRegularModel.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.smallValuationMemPowOfRegularModel (p := p)

theorem hasUniquePDegreeOfFrobeniusFinite : HasUniquePDegreeOfFrobeniusFinite.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.hasUniquePDegreeOfFrobeniusFinite (p := p)

theorem frobeniusFiniteOfHasPDegree : FrobeniusFiniteOfHasPDegree.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.frobeniusFiniteOfHasPDegree (p := p)

theorem pBasisLiftUniqueOfNilpotent : PBasisLiftUniqueOfNilpotent.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.pBasisLiftUniqueOfNilpotent (p := p)

theorem pBasisLiftUniqueOfAdicComplete : PBasisLiftUniqueOfAdicComplete.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.pBasisLiftUniqueOfAdicComplete (p := p)

theorem existsUniqueTaylorMap : ExistsUniqueTaylorMap.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.existsUniqueTaylorMap (p := p)

theorem ringHomEqOfValuationClosePBasis : RingHomEqOfValuationClosePBasis.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.ringHomEqOfValuationClosePBasis (p := p)

theorem pDegreeAddTrdeg : PDegreeAddTrdeg.{u} p := Desingularization.LogResolution.PBasisDegree.PDegree.pDegreeAddTrdeg (p := p)

theorem kaehlerBasisOfPBasis : KaehlerBasisOfPBasis.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.kaehlerBasisOfPBasis (p := p)

theorem regularIffKaehlerLocallyGenerated : RegularIffKaehlerLocallyGenerated.{u} p := PBasisComponents.regularIffKaehlerLocallyGenerated_of_pDegreeAddTrdeg (p := p) (pDegreeAddTrdeg p)

theorem existsLiftModPowOfPIndepConductor : ExistsLiftModPowOfPIndepConductor.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.LiftModPowConductor.existsLiftModPowOfPIndepConductor (p := p)

theorem ringHomEqOfValuationCloseConductor : RingHomEqOfValuationCloseConductor.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.LiftModPowConductor.ringHomEqOfValuationCloseConductor (p := p)

theorem existsConductorPBasisLocalization : ExistsConductorPBasisLocalization.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.LiftModPowConductor.existsConductorPBasisLocalization (p := p)

theorem pBasisNormedUniqueness : PBasisNormedUniqueness.{u} p := ⟨ringHomEqOfValuationCloseConductor p, ringHomEqOfValuationClosePBasis p⟩

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties
