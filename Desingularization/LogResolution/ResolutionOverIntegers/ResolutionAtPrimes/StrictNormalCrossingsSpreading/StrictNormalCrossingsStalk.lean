import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionAtPrimes
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

section LinearIndependentCotangent

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus

open IsLocalRing

def LinearIndependentCotangent {R : Type*} [CommRing R] [IsLocalRing R] {k : ℕ} (x : Fin k → R) : Prop :=
  (∀ i, x i ∈ maximalIdeal R) ∧
    ∀ r : Fin k → R, ∑ i, r i * x i ∈ maximalIdeal R ^ 2 → ∀ i, r i ∈ maximalIdeal R

theorem sum_residue_smul_toCotangent {R : Type*} [CommRing R] [IsLocalRing R] {k : ℕ} (x : Fin k → R)
    (hx : ∀ i, x i ∈ maximalIdeal R) (r : Fin k → R) :
    ∑ i, residue R (r i) • (maximalIdeal R).toCotangent ⟨x i, hx i⟩ =
      (maximalIdeal R).toCotangent ⟨∑ i, r i * x i,
        Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hx i)⟩ := by
  have h1 : ∀ i, residue R (r i) • (maximalIdeal R).toCotangent ⟨x i, hx i⟩ =
      (maximalIdeal R).toCotangent (r i • ⟨x i, hx i⟩) := by
    intro i
    change algebraMap R (ResidueField R) (r i) • _ = _
    rw [algebraMap_smul, map_smul]
  simp_rw [h1, ← map_sum]
  congr 1
  ext
  simp

theorem linearIndependent_toCotangent_iff {R : Type*} [CommRing R] [IsLocalRing R] {k : ℕ} (x : Fin k → R)
    (hx : ∀ i, x i ∈ maximalIdeal R) :
    LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent ⟨x i, hx i⟩) ↔
      LinearIndependentCotangent x := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h
    refine ⟨hx, fun r hr i => ?_⟩
    have := h (fun i => residue R (r i))
      (by rw [sum_residue_smul_toCotangent]; exact (Ideal.toCotangent_eq_zero _ _).mpr hr)
    exact (residue_eq_zero_iff _).mp (this i)
  · rintro ⟨-, h⟩ g hg i
    choose r hr using fun i => residue_surjective (R := R) (g i)
    have hg' : ∑ i, residue R (r i) • (maximalIdeal R).toCotangent ⟨x i, hx i⟩ = 0 := by
      simp_rw [hr]; exact hg
    rw [sum_residue_smul_toCotangent, Ideal.toCotangent_eq_zero] at hg'
    rw [← hr i]
    exact (residue_eq_zero_iff _).mpr (h r hg' i)

theorem mem_maximalIdeal_iff_of_surjective {B C : Type*} [CommRing B] [CommRing C] [IsLocalRing B] [IsLocalRing C]
    (φ : B →+* C) (hφ : Function.Surjective φ) (b : B) :
    b ∈ maximalIdeal B ↔ φ b ∈ maximalIdeal C := by
  have := IsLocalHom.of_surjective φ hφ
  rw [← Ideal.mem_comap, maximalIdeal_comap]

theorem map_maximalIdeal_sq_of_surjective {B C : Type*} [CommRing B] [CommRing C] [IsLocalRing B] [IsLocalRing C]
    (φ : B →+* C) (hφ : Function.Surjective φ) :
    (maximalIdeal B ^ 2).map φ = maximalIdeal C ^ 2 := by
  rw [Ideal.map_pow, map_maximalIdeal_of_surjective φ hφ]

theorem linearIndependentCotangent_map_ringEquiv {B C : Type*} [CommRing B] [CommRing C] [IsLocalRing B] [IsLocalRing C]
    (e : B ≃+* C) {k : ℕ} (x : Fin k → B) (h : LinearIndependentCotangent x) : LinearIndependentCotangent (fun i => e (x i)) := by
  have hφ : Function.Surjective (e : B →+* C) := e.surjective
  refine ⟨fun i => (mem_maximalIdeal_iff_of_surjective (e : B →+* C) hφ _).mp (h.1 i), fun r hr i => ?_⟩
  have h2 : e.symm (∑ i, r i * e (x i)) ∈ maximalIdeal B ^ 2 := by
    have := Ideal.mem_map_of_mem (e.symm : C →+* B) hr
    rwa [map_maximalIdeal_sq_of_surjective (e.symm : C →+* B) e.symm.surjective] at this
  have h3 := h.2 (fun i => e.symm (r i)) (by simpa [map_sum, map_mul] using h2) i
  have := (mem_maximalIdeal_iff_of_surjective (e : B →+* C) hφ _).mp h3
  simpa using this

theorem exists_isRegularParameterSystem_append {R : Type*} [CommRing R] [IsRegularLocalRing R] {k : ℕ} (x : Fin k → R)
    (h : LinearIndependentCotangent x) : ∃ (l : ℕ) (y : Fin l → R),
      Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R (k + l) (Fin.append x y) := by
  classical
  set toC := (maximalIdeal R).toCotangent
  let gx : Fin k → maximalIdeal R := fun i => ⟨x i, h.1 i⟩
  have hv : LinearIndependent (ResidueField R) (fun i => toC (gx i)) := (linearIndependent_toCotangent_iff x h.1).mpr h
  set W : Submodule (ResidueField R) (CotangentSpace R) :=
    Submodule.span (ResidueField R) (Set.range fun i => toC (gx i))
  set l := Module.finrank (ResidueField R) (CotangentSpace R ⧸ W)
  let b := Module.finBasis (ResidueField R) (CotangentSpace R ⧸ W)
  have hsurj : ∀ q : CotangentSpace R ⧸ W, ∃ u : maximalIdeal R, W.mkQ (toC u) = q := fun q => by
    obtain ⟨v, rfl⟩ := W.mkQ_surjective q
    obtain ⟨u, rfl⟩ := Ideal.toCotangent_surjective _ v
    exact ⟨u, rfl⟩
  choose w hw using fun j => hsurj (b j)
  let g : Fin (k + l) → maximalIdeal R := Fin.append gx w
  have hdim : ((k + l : ℕ) : WithBot ℕ∞) = ringKrullDim R := by
    rw [← (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance]
    have h1 := Submodule.finrank_quotient_add_finrank W
    have h2 : Module.finrank (ResidueField R) W = k := by
      rw [finrank_span_eq_card hv, Fintype.card_fin]
    congr 2
    omega
  refine ⟨l, fun j => (w j : R), ?_, hdim⟩
  have hgv : (Fin.append x (fun j => (w j : R))) = fun i => (g i : R) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      show x j = ((Fin.append gx w (Fin.castAdd l j) : maximalIdeal R) : R)
      rw [Fin.append_left]
    · simp only [Fin.append_right]
      show (w j : R) = ((Fin.append gx w (Fin.natAdd k j) : maximalIdeal R) : R)
      rw [Fin.append_right]
  rw [hgv]
  have hspan : Submodule.span (ResidueField R) (toC '' Set.range g) = ⊤ := by
    rw [eq_top_iff]
    intro u _
    set S := Submodule.span (ResidueField R) (toC '' Set.range g)
    have hWS : W ≤ S := Submodule.span_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨g (Fin.castAdd l i), ⟨_, rfl⟩, by simp [g]⟩)
    have hwS : ∀ j, toC (w j) ∈ S := fun j =>
      Submodule.subset_span ⟨g (Fin.natAdd k j), ⟨_, rfl⟩, by simp [g]⟩
    have hu := b.sum_repr (W.mkQ u)
    have hmem : u - ∑ j, (b.repr (W.mkQ u) j) • toC (w j) ∈ W := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change W.mkQ (u - ∑ j, (b.repr (W.mkQ u) j) • toC (w j)) = 0
      rw [map_sub, map_sum]
      simp_rw [map_smul, hw]
      rw [hu, sub_self]
    have := S.add_mem (hWS hmem)
      (S.sum_mem (t := Finset.univ) fun j _ => S.smul_mem (b.repr (W.mkQ u) j) (hwS j))
    simpa using this
  rw [CotangentSpace.span_image_eq_top_iff] at hspan
  have := congrArg (Submodule.map (maximalIdeal R).subtype) hspan
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at this
  exact this

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus

end LinearIndependentCotangent

section CotangentIndependenceNeighborhood

open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus

theorem localRingHom_surjective {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (h : Function.Surjective f) (P : Ideal S) [P.IsPrime] :
    Function.Surjective (Localization.localRingHom (P.comap f) P f rfl) := by
  intro y
  obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
  obtain ⟨a', rfl⟩ := h a
  obtain ⟨t', ht'⟩ := h t
  have ht'' : t' ∈ (P.comap f).primeCompl := by
    show f t' ∉ P
    rw [ht']
    exact t.2
  refine ⟨IsLocalization.mk' _ a' ⟨t', ht''⟩, ?_⟩
  rw [Localization.localRingHom_mk']
  congr 1
  exact Subtype.ext ht'

theorem exists_notMem_forall_mul_mem_span_of_map_le {P : Type*} [CommRing P] [IsNoetherianRing P] (K : Ideal P) {c : ℕ}
    (a : Fin c → P) (z : Ideal P) [z.IsPrime]
    (hle : K.map (algebraMap P (Localization.AtPrime z)) ≤
      (Ideal.span (Set.range a)).map (algebraMap P (Localization.AtPrime z))) :
    ∃ s ∉ z, ∀ x ∈ K, s * x ∈ Ideal.span (Set.range a) := by
  classical
  set J : Ideal P := Ideal.span (Set.range a)
  have ht : ∀ g ∈ K, ∃ t ∉ z, t * g ∈ J := by
    intro g hg
    obtain ⟨⟨x, m'⟩, h⟩ := (IsLocalization.mem_map_algebraMap_iff z.primeCompl _).mp
      (hle (Ideal.mem_map_of_mem _ hg))
    rw [← map_mul] at h
    obtain ⟨c', hc'⟩ := (IsLocalization.eq_iff_exists z.primeCompl (Localization.AtPrime z)).mp h
    refine ⟨c'.1 * m'.1, fun hc => (Ideal.IsPrime.mem_or_mem ‹_› hc).elim c'.2 m'.2, ?_⟩
    have : (c' : P) * x.1 ∈ J := J.mul_mem_left _ x.2
    rw [← hc'] at this
    convert this using 1
    ring
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian K : K.FG)
  choose t ht1 ht2 using fun g : T => ht g (hT ▸ Ideal.subset_span g.2)
  refine ⟨∏ g : T, t g, fun h => ?_, ?_⟩
  · have : (∏ g : T, t g) ∈ z.primeCompl := prod_mem (fun g _ => ht1 g)
    exact this h
  · have : K ≤ J.colon (Ideal.span {∏ g : T, t g}) := by
      rw [← hT, Ideal.span_le]
      intro g hg
      refine Submodule.mem_colon_span_singleton.mpr ?_
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem t (Finset.mem_univ (⟨g, hg⟩ : T))
      have := J.mul_mem_left k (ht2 ⟨g, hg⟩)
      rw [smul_eq_mul, hk]
      convert this using 1
      ring
    intro x hx
    have := Submodule.mem_colon_span_singleton.mp (this hx)
    rw [smul_eq_mul] at this
    rw [mul_comm]
    exact this

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus

end CotangentIndependenceNeighborhood

section StrictNormalCrossingsStalk

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus

theorem exists_localizationAtPrime_ringEquiv_stalk {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (y : X) (hy : y ∈ U) :
    ∃ e : Localization.AtPrime (hU.primeIdealOf ⟨y, hy⟩).asIdeal ≃+* X.presheaf.stalk y,
      ∀ a : Γ(X, U), e (algebraMap _ _ a) = X.presheaf.germ U y hy a := by
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨y, hy⟩
  have := hU.isLocalization_stalk ⟨y, hy⟩
  refine ⟨(IsLocalization.algEquiv (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
    (Localization.AtPrime (hU.primeIdealOf ⟨y, hy⟩).asIdeal) (X.presheaf.stalk y)).toRingEquiv,
    fun a => ?_⟩
  exact (IsLocalization.algEquiv (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
    (Localization.AtPrime (hU.primeIdealOf ⟨y, hy⟩).asIdeal) (X.presheaf.stalk y)).commutes a

theorem germ_mem_maximalIdeal_iff {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (y : X) (hy : y ∈ U)
    (a : Γ(X, U)) :
    X.presheaf.germ U y hy a ∈ maximalIdeal (X.presheaf.stalk y) ↔
      a ∈ (hU.primeIdealOf ⟨y, hy⟩).asIdeal := by
  obtain ⟨e, he⟩ := exists_localizationAtPrime_ringEquiv_stalk hU y hy
  rw [← he]
  have hs : Function.Surjective (e : Localization.AtPrime (hU.primeIdealOf ⟨y, hy⟩).asIdeal →+*
    X.presheaf.stalk y) := e.surjective
  exact (mem_maximalIdeal_iff_of_surjective _ hs _).symm.trans
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _)

theorem isUnit_germ_iff_notMem_primeIdealOf {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (y : X) (hy : y ∈ U)
    (a : Γ(X, U)) :
    IsUnit (X.presheaf.germ U y hy a) ↔ a ∉ (hU.primeIdealOf ⟨y, hy⟩).asIdeal := by
  rw [← germ_mem_maximalIdeal_iff hU y hy, mem_maximalIdeal, mem_nonunits_iff, not_not]

theorem isRegularLocalRing_stalk_iff {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (y : X) (hy : y ∈ U) :
    IsRegularLocalRing (X.presheaf.stalk y) ↔
      IsRegularLocalRing (Localization.AtPrime (hU.primeIdealOf ⟨y, hy⟩).asIdeal) := by
  obtain ⟨e, -⟩ := exists_localizationAtPrime_ringEquiv_stalk hU y hy
  exact ⟨fun _ => IsRegularLocalRing.of_ringEquiv e.symm, fun _ => IsRegularLocalRing.of_ringEquiv e⟩

theorem linearIndependentCotangent_germ_iff {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (y : X) (hy : y ∈ U)
    {k : ℕ} (g : Fin k → Γ(X, U)) :
    LinearIndependentCotangent (fun i => X.presheaf.germ U y hy (g i)) ↔
      LinearIndependentCotangent (fun i => algebraMap _ (Localization.AtPrime (hU.primeIdealOf ⟨y, hy⟩).asIdeal) (g i)) := by
  obtain ⟨e, he⟩ := exists_localizationAtPrime_ringEquiv_stalk hU y hy
  constructor
  · intro h
    have := linearIndependentCotangent_map_ringEquiv e.symm _ h
    simpa [← he] using this
  · intro h
    have := linearIndependentCotangent_map_ringEquiv e _ h
    simpa [he] using this

theorem linearIndependentCotangent_of_isRegularParameterSystem {R : Type*} [CommRing R] [IsRegularLocalRing R] {n : ℕ} (x : Fin n → R)
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R n x) : LinearIndependentCotangent x := by
  have hx : ∀ i, x i ∈ maximalIdeal R := fun i => h.1 ▸ Ideal.subset_span ⟨i, rfl⟩
  refine (linearIndependent_toCotangent_iff x hx).mp ?_
  have hspan : Submodule.span R (Set.range fun i => (⟨x i, hx i⟩ : maximalIdeal R)) = ⊤ := by
    apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact h.1
  have hspan' : Submodule.span (ResidueField R)
      ((maximalIdeal R).toCotangent '' Set.range fun i => (⟨x i, hx i⟩ : maximalIdeal R)) = ⊤ :=
    (CotangentSpace.span_image_eq_top_iff).mpr hspan
  rw [← Set.range_comp] at hspan'
  refine linearIndependent_of_top_le_span_of_card_eq_finrank hspan'.ge ?_
  have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
  rw [← h.2] at h1
  simp only [Fintype.card_fin]
  exact_mod_cast h1.symm

theorem linearIndependentCotangent_comp_injective {R : Type*} [CommRing R] [IsLocalRing R] {n k : ℕ} (x : Fin n → R)
    (h : LinearIndependentCotangent x) (ι : Fin k → Fin n) (hι : Function.Injective ι) : LinearIndependentCotangent (fun j => x (ι j)) := by
  have hx := h.1
  have := ((linearIndependent_toCotangent_iff x hx).mpr h).comp ι hι
  exact (linearIndependent_toCotangent_iff _ (fun j => hx (ι j))).mp this

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification

theorem isStrictNormalCrossingsDivisorAt_of_germ {X : Scheme.{u}} (D : X.IdealSheafData) (U : X.affineOpens) {n : ℕ}
    (f : Fin n → Γ(X, U.1)) (J : Finset (Fin n)) (hD : D.ideal U = Ideal.span {∏ i ∈ J, f i})
    (y : X) (hy : y ∈ U.1) (T : Finset (Fin n)) (hTJ : T ⊆ J)
    (hunits : ∀ i ∈ J, i ∉ T → f i ∉ (U.2.primeIdealOf ⟨y, hy⟩).asIdeal)
    (hreg : IsRegularLocalRing (X.presheaf.stalk y))
    (hind : LinearIndependentCotangent (fun j : Fin T.card => X.presheaf.germ U.1 y hy (f (T.equivFin.symm j)))) :
    IsStrictNormalCrossingsDivisorAt D y := by
  classical
  set P := (U.2.primeIdealOf ⟨y, hy⟩).asIdeal
  obtain ⟨l, yv, hrs⟩ := exists_isRegularParameterSystem_append _ hind
  obtain ⟨e, he⟩ := exists_localizationAtPrime_ringEquiv_stalk U.2 y hy
  choose bt hbt using fun j => IsLocalization.mk'_surjective P.primeCompl (e.symm (yv j))
  have hgb : ∀ j, X.presheaf.germ U.1 y hy (bt j).1 =
      yv j * X.presheaf.germ U.1 y hy ((bt j).2 : Γ(X, U.1)) := by
    intro j
    rw [← he, ← he, ← e.apply_symm_apply (yv j), ← hbt j, ← map_mul, IsLocalization.mk'_spec]
  set u := ∏ i ∈ J.filter (· ∉ T), f i
  set σ : Γ(X, U.1) := (∏ j, ((bt j).2 : Γ(X, U.1))) * u
  have hσP : σ ∈ P.primeCompl := by
    refine Submonoid.mul_mem _ (Submonoid.prod_mem _ fun j _ => (bt j).2.2)
      (Submonoid.prod_mem _ fun i hi => ?_)
    rw [Finset.mem_filter] at hi
    exact hunits i hi.1 hi.2
  have hyV : y ∈ X.basicOpen σ := by
    rw [Scheme.mem_basicOpen _ _ _ hy, isUnit_germ_iff_notMem_primeIdealOf U.2 y hy]
    exact hσP
  set ρ := (X.presheaf.map (homOfLE (X.basicOpen_le σ)).op).hom
  have hσu : IsUnit (ρ σ) := X.toRingedSpace.isUnit_res_basicOpen σ
  have htu : ∀ j, IsUnit (ρ ((bt j).2 : Γ(X, U.1))) := fun j =>
    isUnit_of_dvd_unit (map_dvd ρ (dvd_mul_of_dvd_left
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) u)) hσu
  have huu : IsUnit (ρ u) := isUnit_of_dvd_unit (map_dvd ρ (dvd_mul_left u _)) hσu
  have hgerm : ∀ a : Γ(X, U.1), X.presheaf.germ (X.basicOpen σ) y hyV (ρ a) = X.presheaf.germ U.1 y hy a :=
    fun a => X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le σ)) y hyV a
  let hsec : Fin (T.card + l) → Γ(X, X.basicOpen σ) := Fin.append (fun j => ρ (f (T.equivFin.symm j)))
    (fun j => ρ (bt j).1 * (((htu j).unit⁻¹ : Γ(X, X.basicOpen σ)ˣ) : Γ(X, X.basicOpen σ)))
  have hrsop : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem (X.presheaf.stalk y) (T.card + l)
      (fun i => X.presheaf.germ (X.basicOpen σ) y hyV (hsec i)) := by
    convert hrs using 1
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [hsec, Fin.append_left, hgerm]
    · simp only [hsec, Fin.append_right, map_mul, hgerm, hgb]
      have h1 : X.presheaf.germ (X.basicOpen σ) y hyV (ρ ((bt j).2 : Γ(X, U.1))) *
          X.presheaf.germ (X.basicOpen σ) y hyV
            (((htu j).unit⁻¹ : Γ(X, X.basicOpen σ)ˣ) : Γ(X, X.basicOpen σ)) = 1 := by
        rw [← map_mul, IsUnit.mul_val_inv, map_one]
      rw [← hgerm, mul_assoc, h1, mul_one]
  have hV : (D.ideal (X.affineBasicOpen σ) : Ideal Γ(X, X.basicOpen σ)) = (D.ideal U).map ρ :=
    (D.map_ideal_basicOpen U σ).symm
  have hsplit : ∏ i ∈ J, f i = (∏ i ∈ T, f i) * u := by
    rw [← Finset.prod_filter_mul_prod_filter_not J (· ∈ T)]
    congr 2
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hTJ h, h⟩⟩
  have hprod : ∏ i ∈ Finset.univ.map (Fin.castAddEmb l), hsec i = ρ (∏ i ∈ T, f i) := by
    rw [Finset.prod_map]
    simp only [hsec, Fin.coe_castAddEmb, Fin.append_left, map_prod]
    rw [← Finset.prod_coe_sort T]
    exact Equiv.prod_comp T.equivFin.symm (fun i : T => ρ (f i))
  have hid : (D.ideal (X.affineBasicOpen σ) : Ideal Γ(X, X.basicOpen σ)) =
      Ideal.span {∏ i ∈ Finset.univ.map (Fin.castAddEmb l), hsec i} := by
    rw [hV, hD, Ideal.map_span, Set.image_singleton, hprod, hsplit, map_mul,
      Ideal.span_singleton_mul_right_unit huu]
  exact ⟨hreg, X.affineBasicOpen σ, hyV, T.card + l, hsec, Finset.univ.map (Fin.castAddEmb l), hrsop, hid⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus

end StrictNormalCrossingsStalk
