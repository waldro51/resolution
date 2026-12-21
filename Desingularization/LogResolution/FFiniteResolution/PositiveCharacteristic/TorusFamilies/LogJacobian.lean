module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslation
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

section TranscendenceDegreeAdjoin

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k]

section
open IntermediateField
variable {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem trdeg_sup_adjoin_eq_add_one_of_transcendental {l : IntermediateField k Ω} {T : Ω} (h : Transcendental l T) :
    Algebra.trdeg k (l ⊔ k⟮T⟯ : IntermediateField k Ω) = Algebra.trdeg k l + 1 := by
  set E := (l ⊔ k⟮T⟯ : IntermediateField k Ω) with hE
  have hle : l ≤ E := le_sup_left
  have hT : T ∈ E := (le_sup_right : k⟮T⟯ ≤ E) (mem_adjoin_simple_self k T)
  let _ : Algebra l E := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower k l E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul l E := (faithfulSMul_iff_algebraMap_injective l E).2 (algebraMap l E).injective
  let φ : E →ₐ[l] Ω := { E.val.toRingHom with commutes' := fun _ => rfl }
  have hφ : Function.Injective φ := Subtype.val_injective
  let T' : E := ⟨T, hT⟩
  have hsub : ∀ z ∈ E, z ∈ IntermediateField.adjoin l ({T} : Set Ω) := by
    intro z hz
    have : E ≤ (IntermediateField.adjoin l ({T} : Set Ω)).restrictScalars k := by
      refine sup_le (fun x hx => ?_) ?_
      · exact (IntermediateField.adjoin l ({T} : Set Ω)).algebraMap_mem ⟨x, hx⟩
      · rw [IntermediateField.adjoin_simple_le_iff]
        exact mem_adjoin_simple_self l T
    exact this hz
  have hmap : (Algebra.adjoin l (Set.range fun _ : PUnit.{u+1} => T')).map φ =
      Algebra.adjoin l ({T} : Set Ω) := by
    rw [AlgHom.map_adjoin, Set.range_const, Set.image_singleton]; rfl
  have hbasis : IsTranscendenceBasis l (fun _ : PUnit.{u+1} => T') := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_unique_type_iff.2 fun ha => h (ha.algHom φ), ⟨fun e => ?_⟩⟩
    obtain ⟨r, hr, s, hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.1 (hsub e e.2)
    rw [← hmap] at hr hs
    obtain ⟨r', hr', rfl⟩ := Subalgebra.mem_map.mp hr
    obtain ⟨s', hs', rfl⟩ := Subalgebra.mem_map.mp hs
    by_cases hs0 : s' = 0
    · have : e = 0 := hφ (by rw [map_zero]; show (e : Ω) = 0; rw [hrs, hs0, map_zero, div_zero])
      rw [this]; exact isAlgebraic_zero
    refine ⟨Polynomial.C ⟨s', hs'⟩ * Polynomial.X - Polynomial.C ⟨r', hr'⟩, fun hp => hs0 ?_, ?_⟩
    · have := congrArg (fun q => q.coeff 1) hp
      have h1 := (by simpa [Polynomial.coeff_C] using this :
        (⟨s', hs'⟩ : Algebra.adjoin l (Set.range fun _ : PUnit.{u+1} => T')) = 0)
      exact congrArg Subtype.val h1
    · apply hφ
      have hs0' : φ s' ≠ 0 := fun h0 => hs0 (hφ (by rw [h0, map_zero]))
      have he : φ e = φ r' / φ s' := hrs
      simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_zero]
      show φ s' * φ e - φ r' = 0
      rw [he, mul_div_cancel₀ _ hs0', sub_self]
  rw [← trdeg_add_eq k l (A := E), ← hbasis.cardinalMk_eq_trdeg]
  simp
end

theorem trdeg_eq_trdeg_add_one_of_adjoin_eq_top {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K')
    (hind : AlgebraicIndependent i.fieldRange (fun _ : Unit => T))
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range (fun _ : Unit => T)) = ⊤) :
    Algebra.trdeg k K' = Algebra.trdeg k K + 1 := by
  have htr : Transcendental i.fieldRange T := algebraicIndependent_unique_type_iff.1 hind
  have h1 := trdeg_sup_adjoin_eq_add_one_of_transcendental (k := k) htr
  have hsup : (i.fieldRange ⊔ IntermediateField.adjoin k {T} : IntermediateField k K') = ⊤ := by
    rw [← hgen, IntermediateField.adjoin_union, Set.range_const, ← AlgHom.coe_fieldRange,
      IntermediateField.adjoin_self]
  rw [hsup] at h1
  rw [← (IntermediateField.topEquiv (F := k) (E := K')).trdeg_eq, h1,
    (AlgEquiv.ofInjectiveField i).trdeg_eq]
  rfl
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions

end TranscendenceDegreeAdjoin

section ExpansionUnitMultiples

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem subset_spanIn {R : Subalgebra k K} {S : Set K} : S ⊆ spanIn R S := Submodule.subset_span

theorem spanIn_subset_spanIn_of_le {R R' : Subalgebra k K} {S T : Set K} (h : R ≤ R') (hS : S ⊆ spanIn R' T) :
    spanIn R S ⊆ spanIn R' T := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact (Submodule.span R' T).zero_mem
  | add x y _ _ hx hy => exact (Submodule.span R' T).add_mem hx hy
  | smul a x _ hx =>
    have : a • x = (⟨a, h a.2⟩ : R') • x := rfl
    rw [this]; exact (Submodule.span R' T).smul_mem _ hx

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {g x : K} : x ∈ spanIn R {g} ↔ ∃ r ∈ R, x = r * g := by
  change x ∈ Submodule.span R {g} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem spanIn_eq_spanIn_singleton_of_subset {R : Subalgebra k K} {S : Set K} {g : K} (hg : g ∈ S) (hS : S ⊆ spanIn R {g}) :
    spanIn R S = spanIn R {g} :=
  Set.Subset.antisymm (spanIn_subset_spanIn_of_le le_rfl hS)
    (spanIn_subset_spanIn_of_le le_rfl (Set.singleton_subset_iff.2 (subset_spanIn hg)))

theorem dominates_trans {R S T : Subalgebra k K} (h1 : Dominates T S) (h2 : Dominates S R) : Dominates T R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem hasCoeffsIn_mono {σ : Type} {S S' : Set K} (h : S ⊆ S') {F : MvPowerSeries σ K} (hF : HasCoeffsIn S F) :
    HasCoeffsIn S' F := fun d => h (hF d)

theorem isUnitMultiple_mono {σ : Type} {R R' : Subalgebra k K} (h : R ≤ R') {τ : K → MvPowerSeries σ K} {m : K}
    (hs : IsUnitMultiple R τ m) : IsUnitMultiple R' τ m := by
  obtain ⟨u, hu, h1, h2⟩ := hs
  exact ⟨u, fun d => h (hu d), h1, h2⟩

theorem hasCoeffsIn_mul {σ : Type} {R : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn R F) (hG : HasCoeffsIn R G) :
    HasCoeffsIn R (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact R.sum_mem fun p _ => R.mul_mem (hF _) (hG _)

theorem isUnitMultiple_div (hA : PowerSeriesMapProperties k) {σ : Type} {R : Subalgebra k K} (τ : PowerSeriesHom k K σ) {m m' : K}
    (h1 : IsUnitMultiple R τ m) (h2 : IsUnitMultiple R τ m') (hm' : m' ≠ 0) : IsUnitMultiple R τ (m / m') := by
  obtain ⟨u, hu, hu1, hτu⟩ := h1
  obtain ⟨u', hu', hu'1, hτu'⟩ := h2
  have hU : IsUnitIn R (constantCoeff u') := by
    rw [hu'1]; exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  obtain ⟨hinv, hmul⟩ := hA.coefIn_inv hu' hU
  refine ⟨u * u'⁻¹, hasCoeffsIn_mul hu hinv, ?_, ?_⟩
  · have := congrArg constantCoeff hmul
    rw [map_mul, hu'1, one_mul, map_one] at this
    rw [map_mul, hu1, this, one_mul]
  · have e1 : τ (m / m') * τ m' = τ m := by rw [← map_mul, div_mul_cancel₀ m hm']
    have e2 : (C m' : MvPowerSeries σ K) * C m'⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hm', map_one]
    calc τ (m / m') = τ (m / m') * ((C m' * C m'⁻¹) * (u' * u'⁻¹)) := by
          rw [e2, hmul, mul_one, mul_one]
      _ = (τ (m / m') * (C m' * u')) * (C m'⁻¹ * u'⁻¹) := by ring
      _ = C m * u * (C m'⁻¹ * u'⁻¹) := by rw [← hτu', e1, hτu]
      _ = C (m / m') * (u * u'⁻¹) := by rw [div_eq_mul_inv, map_mul]; ring

theorem isUnitMultiple_bot_of_expansion_eq_C {σ : Type} {τ : K → MvPowerSeries σ K} {T : K} (h : τ T = C T) :
    IsUnitMultiple (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) τ T :=
  ⟨1, fun d => by
    classical
    rw [coeff_one]; split_ifs
    · exact (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) _).one_mem
    · exact (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) _).zero_mem, by simp, by rw [h, mul_one]⟩

theorem isUnitMultiple_bot_of_expansion_eq_C_mul_one_add_X {σ : Type} {τ : K → MvPowerSeries σ K} {T : K} {s : σ} (h : τ T = C T * (1 + X s)) :
    IsUnitMultiple (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) τ T :=
  ⟨1 + X s, fun d => by
    classical
    rw [map_add, coeff_one, coeff_X]
    refine (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) _).add_mem ?_ ?_ <;> split_ifs <;>
      first
        | exact (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) _).one_mem
        | exact (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) _).zero_mem, by simp, h⟩
end

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_comap_iff {i : K →ₐ[k] K'} {z : Subalgebra k K'} {x : K} : x ∈ z.comap i ↔ i x ∈ z := Iff.rfl

theorem isUnitIn_of_isUnitIn_map {i : K →ₐ[k] K'} {R : Subalgebra k K} {f : K} (hf : f ∈ R) (h : IsUnitIn (R.map i) (i f)) :
    IsUnitIn R f := by
  obtain ⟨-, h0, hinv⟩ := h
  obtain ⟨r, hr, hr'⟩ := Subalgebra.mem_map.1 hinv
  have hf0 : f ≠ 0 := by rintro rfl; exact h0 (map_zero i)
  have : r = f⁻¹ := (i : K →+* K').injective (by show i r = i f⁻¹; rw [map_inv₀]; exact hr')
  exact ⟨hf, hf0, this ▸ hr⟩

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {z : Subalgebra k K'} (hz : BirationalSubalgebras.IsLocalSubalgebra z) : BirationalSubalgebras.IsLocalSubalgebra (z.comap i) := by
  have key : ∀ y, i y ∈ z → IsUnitIn z (i y) → IsUnitIn (z.comap i) y := by
    intro y hy hu
    obtain ⟨_, h0, hinv⟩ := hu
    refine ⟨mem_comap_iff.2 hy, fun h => h0 (by rw [h, map_zero]), ?_⟩
    rw [mem_comap_iff, map_inv₀]; exact hinv
  intro x hx
  have hx' : i x ∈ z := mem_comap_iff.1 hx
  rcases hz _ hx' with h | h
  · exact Or.inl (key x hx' h)
  · refine Or.inr (key (1 - x) ?_ ?_)
    · rw [map_sub, map_one]; exact h.1
    · rw [map_sub, map_one]; exact h

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {z : Subalgebra k K'} {R : Subalgebra k K} (h : Dominates z (R.map i)) :
    Dominates (z.comap i) R := by
  refine ⟨fun r hr => mem_comap_iff.2 (h.1 (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩)), ?_⟩
  rintro f ⟨hf, hnu⟩
  have hfm : i f ∈ R.map i := Subalgebra.mem_map.2 ⟨f, hf, rfl⟩
  have h1 : i f ∈ nonUnitsIn (R.map i) := ⟨hfm, fun hu => hnu (isUnitIn_of_isUnitIn_map hf hu)⟩
  obtain ⟨hz, hnz⟩ := h.2 h1
  refine ⟨mem_comap_iff.2 hz, fun hu => hnz ?_⟩
  obtain ⟨_, h0, hinv⟩ := hu
  refine ⟨hz, (map_ne_zero i).2 h0, ?_⟩
  have := mem_comap_iff.1 hinv
  rwa [map_inv₀] at this

theorem coeff_expansion_of_inducesPresentation {i : K →ₐ[k] K'} {p₀ : LocalPresentation k K} {p : LocalPresentation k K'}
    (h : InducesPresentation ⊤ (i.comp (Subalgebra.val ⊤)) p₀ p) : ∃ hN : p.N = p₀.N, ∀ f d,
    coeff d (p.τ (i f)) = i (coeff (Finsupp.equivMapDomain (finCongr hN) d) (p₀.τ f)) := by
  obtain ⟨hN, -, -, hc⟩ := h
  refine ⟨hN, fun f d => ?_⟩
  obtain ⟨_, he⟩ := hc ⟨f, trivial⟩ d
  exact he

theorem isUnitMultiple_map_of_inducesPresentation {i : K →ₐ[k] K'} {p₀ : LocalPresentation k K} {p : LocalPresentation k K'}
    (h : InducesPresentation ⊤ (i.comp (Subalgebra.val ⊤)) p₀ p) {R : Subalgebra k K} {m : K}
    (hs : IsUnitMultiple R p₀.τ m) : IsUnitMultiple (R.map i) p.τ (i m) := by
  obtain ⟨hN, hc⟩ := coeff_expansion_of_inducesPresentation h
  obtain ⟨u, hu, hu1, hτ⟩ := hs
  obtain ⟨u', hcu⟩ : ∃ u' : MvPowerSeries (Fin p.N) K',
      ∀ d, coeff d u' = i (coeff (Finsupp.equivMapDomain (finCongr hN) d) u) :=
    ⟨fun d => _, fun d => rfl⟩
  refine ⟨u', fun d => by rw [hcu]; exact Subalgebra.mem_map.2 ⟨_, hu _, rfl⟩, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, hcu, Finsupp.equivMapDomain_zero,
      coeff_zero_eq_constantCoeff_apply, hu1, map_one]
  · ext d
    rw [hc, hτ, coeff_C_mul, coeff_C_mul, map_mul, hcu]

theorem hasCoeffsIn_map_expansion_of_inducesPresentation {i : K →ₐ[k] K'} {p₀ : LocalPresentation k K} {p : LocalPresentation k K'}
    (h : InducesPresentation ⊤ (i.comp (Subalgebra.val ⊤)) p₀ p) {R : Subalgebra k K} {f : K}
    (hf : HasCoeffsIn R (p₀.τ f)) : HasCoeffsIn (R.map i) (p.τ (i f)) := by
  obtain ⟨hN, hc⟩ := coeff_expansion_of_inducesPresentation h
  intro d
  rw [hc]
  exact Subalgebra.mem_map.2 ⟨_, hf _, rfl⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions

end ExpansionUnitMultiples

section NormalizedBlowupCoherentPoints

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : spanIn R' (spanIn R S) = spanIn R' S :=
  Set.Subset.antisymm (spanIn_subset_spanIn_of_le le_rfl (spanIn_subset_spanIn_of_le h subset_spanIn))
    (spanIn_subset_spanIn_of_le le_rfl (fun x hx => subset_spanIn (subset_spanIn hx)))

theorem isOpenIn_self (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) : IsOpenIn W W :=
  ⟨subset_rfl, fun R hR => by
    obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
    exact ⟨A, hA, hRA, hAW⟩⟩

theorem isPoint_of_mem_of_isNormalSeparatedVariety (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  exact ⟨A, hA, hRA⟩

theorem isLocalSubalgebra_of_mem_of_isNormalSeparatedVariety (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    BirationalSubalgebras.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hW hR
  exact (hB.spec_iff.1 hRA).1

theorem generator_ne_zero_and_mem_of_isCoherentIdeal (hV : VarietyProperties k) (hI : IdealSheafProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ W) {g : K} (hg : J R = spanIn R {g}) : g ≠ 0 ∧ g ∈ R := by
  obtain ⟨hsub, -, S, -, ⟨f, hfS, hf0⟩, hJS⟩ := hI.at_pt (isOpenIn_self hV hW) hJ hR
  have hgJ : g ∈ J R := by rw [hg]; exact subset_spanIn rfl
  refine ⟨?_, hsub hgJ⟩
  rintro rfl
  have hfJ : f ∈ J R := by rw [hJS]; exact subset_spanIn hfS
  rw [hg] at hfJ
  obtain ⟨r, -, rfl⟩ := mem_spanIn_singleton_iff.1 hfJ
  exact hf0 (mul_zero r)
end

variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf k A.K} {V : BirationalSpace k A.K}
  {C : TorusVarietyWithBoundary k B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf k B.K}

theorem isNormalSeparatedVariety_normalizedBlowup (hN : NormalizedBlowupProperties k) (hS : IsBallLocalization A B i T N s V C c J') : IsNormalSeparatedVariety (normalizedBlowup A.space s) :=
  (hN.var A.F.var hS.st.1.1).1

theorem exists_unique_points_under_of_dominates (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hS : IsBallLocalization A B i T N s V C c J') {z : Subalgebra k B.K}
    (hz : z ∈ C.X) {y : Subalgebra k A.K} (hy : y ∈ V) (hzy : Dominates z (y.map i)) :
    ∃ R0 ∈ B.space, ∃ RA ∈ A.space, Dominates z R0 ∧ Dominates R0 (RA.map i) ∧ Dominates y RA ∧
      ∀ R ∈ A.space, Dominates R0 (R.map i) → R = RA := by
  obtain ⟨R0, hR0, -, -, -, -, -, -, hzR0⟩ := hS.loc.op.1 hz
  have hR0' := hR0
  rw [hS.cube.X_eq] at hR0'
  obtain ⟨RA, hRA, hR0RA, -⟩ := hR0'
  obtain ⟨Ry, hRy, -, -, -, -, -, -, hyRy⟩ := hS.op.1 hy
  have hzl : BirationalSubalgebras.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_of_isNormalSeparatedVariety hB hV C.var hz
  have hSl := isLocalSubalgebra_comap i hzl
  have key : ∀ R ∈ A.space, Dominates R0 (R.map i) → R = Ry := fun R hR hd =>
    hV.dom_eq A.F.var hR hRy hSl (dominates_comap_of_dominates_map i (dominates_trans hzR0 hd)) (dominates_trans (dominates_comap_of_dominates_map i hzy) hyRy)
  have hE := key RA hRA hR0RA
  subst hE
  exact ⟨R0, hR0, RA, hRA, hzR0, hR0RA, hyRy, key⟩

theorem exists_boundaryIdeal_generator_of_dominates (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hCF : BallAppending.CubeProperties k)
    (hS : IsBallLocalization A B i T N s V C c J') {z : Subalgebra k B.K}
    (hz : z ∈ C.X) {y : Subalgebra k A.K} (hy : y ∈ V) (hzy : Dominates z (y.map i)) :
    ∃ g0 : A.K, g0 ∈ monomials A.boundaryIdeal y ∧ A.boundaryIdeal y = spanIn y {g0} ∧ pullback C.X C.π z = spanIn z {i g0} ∧
      T ∈ z ∧ T ≠ 0 ∧ (∃ n : ℕ, i g0 ^ n ∈ spanIn z {T}) ∧
      ∃ R0 ∈ B.space, ∃ RA ∈ A.space, Dominates z R0 ∧ Dominates R0 (RA.map i) ∧ Dominates y RA ∧
        A.F.π RA = spanIn RA {g0} := by
  obtain ⟨R0, hR0, RA, hRA, hzR0, hR0RA, hyRA, key⟩ := exists_unique_points_under_of_dominates hB hV hS hz hy hzy
  obtain ⟨g0, hg0⟩ := A.pp RA hRA
  obtain ⟨hg0ne, hg0RA⟩ := generator_ne_zero_and_mem_of_isCoherentIdeal hV hI A.F.var A.F.idl hRA hg0
  have hyl : BirationalSubalgebras.IsLocalSubalgebra y := isLocalSubalgebra_of_mem_of_isNormalSeparatedVariety hB hV (isNormalSeparatedVariety_normalizedBlowup hN hS) (hS.op.1 hy)
  have hzl : BirationalSubalgebras.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_of_isNormalSeparatedVariety hB hV C.var hz
  have hAy : A.boundaryIdeal y = spanIn y {g0} := by
    show pullback A.F.X A.F.π y = _
    rw [hI.pull_at A.F.var hRA hyl hyRA, hg0, spanIn_spanIn_of_le hyRA.1]
  have hg0y : g0 ∈ y := hyRA.1 hg0RA
  have hmem : i g0 ∈ pullbackIdeal i A.space A.F.π R0 :=
    subset_spanIn ⟨RA, hRA, hR0RA, g0, by rw [hg0]; exact subset_spanIn rfl, rfl⟩
  have hC : pullback C.X C.π z = spanIn z {i g0} := by
    rw [hI.pull_self C.var C.idl hz, hS.loc.π_eq z hz, hI.pull_at B.F.var hR0 hzl hzR0, hS.cube.π_eq R0 hR0]
    show spanIn z (spanIn R0 _) = _
    rw [spanIn_spanIn_of_le hzR0.1]
    apply spanIn_eq_spanIn_singleton_of_subset
    · exact ⟨RA, hRA, hR0RA, g0, by rw [hg0]; exact subset_spanIn rfl, rfl⟩
    · rintro g ⟨R, hR, hd, f, hf, rfl⟩
      obtain rfl := key R hR hd
      rw [hg0] at hf
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hf
      exact mem_spanIn_singleton_iff.2 ⟨i r, hzR0.1 (hR0RA.1 (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩)), by rw [map_mul]⟩
  obtain ⟨-, -, -, -, -, h6, -⟩ := hCF A B i Unit (fun _ => T) (fun _ => N) hS.cube
  obtain ⟨hT0, hTne, hπT⟩ := (h6 ()).2 R0 hR0
  have hg0π : i g0 ∈ B.F.π R0 := by rw [hS.cube.π_eq R0 hR0]; exact hmem
  obtain ⟨-, n, hn⟩ := hπT hg0π
  refine ⟨g0, ⟨hg0y, hg0ne, ?_⟩, hAy, hC, hzR0.1 hT0, hTne, ⟨n, spanIn_subset_spanIn_of_le hzR0.1 subset_spanIn hn⟩,
    R0, hR0, RA, hRA, hzR0, hR0RA, hyRA, hg0⟩
  rw [hAy]
  intro x hx
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hx
  exact ⟨y.mul_mem hr hg0y, 1, by rw [pow_one]; exact mem_spanIn_singleton_iff.2 ⟨r, hr, rfl⟩⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions

end NormalizedBlowupCoherentPoints

section TorusMonomialScaling

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem exists_mem_of_forall₂_of_mem_right {α β : Type*} {R : α → β → Prop} : ∀ {l₁ : List α} {l₂ : List β},
    List.Forall₂ R l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, R a b
  | _, _, .nil => by simp
  | _, _, .cons h t => by
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons.2 (Or.inl rfl), h⟩
    · obtain ⟨a, ha, h'⟩ := exists_mem_of_forall₂_of_mem_right t b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h'⟩

theorem isUnitMultiple_of_mem_monomials (hK : PreservationProperties k) {K : Type u} [Field K] [Algebra k K] {σ : Type} (π : IdealSheaf k K)
    (y : Subalgebra k K) (τ₀ : PowerSeriesHom k K σ) (hmove : IsConstantCoeffSection τ₀) (hpt : IsPoint y) (hkeep : Preserves τ₀ y) {g0 : K}
    (hπ : π y = spanIn y {g0}) (hg0 : g0 ∈ y) (hg0ne : g0 ≠ 0) (hc : HasCoeffsIn (spanIn y {g0}) (τ₀ g0)) :
    ∀ m ∈ monomials π y, IsUnitMultiple y τ₀ m := by
  have hsub : π y ⊆ y := by
    rw [hπ]; intro x hx; obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hx; exact y.mul_mem hr hg0
  have hrad : spanIn y {g0} ⊆ radicalIn y (π y) := fun x hx =>
    ⟨hsub (by rw [hπ]; exact hx), 1, by rw [pow_one]; exact subset_spanIn (by rw [hπ]; exact hx)⟩
  rintro m ⟨hmy, hm0, hmπ⟩
  refine hK.kmono τ₀ hmove hpt hkeep hsub ⟨g0, by rw [hπ]; exact subset_spanIn rfl, hg0ne⟩ ?_ hmy hm0 hmπ
  intro f hf
  rw [hπ] at hf
  exact hasCoeffsIn_mono hrad (hK.kspan τ₀ hkeep (by rintro f rfl; exact hc) f hf)

def KeepsAndScalesMonomials {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (π : IdealSheaf k K)
    (T : K') (y : Subalgebra k K) {σ : Type} (τ : K' → MvPowerSeries σ K') : Prop :=
  (∀ f ∈ y, HasCoeffsIn (y.map i : Set K') (τ (i f))) ∧ (∀ m ∈ monomials π y, IsUnitMultiple (y.map i) τ (i m)) ∧
    IsUnitMultiple (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K') τ T

variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf k A.K} {V : BirationalSpace k A.K}
  {C : TorusVarietyWithBoundary k B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf k B.K}

theorem keepsAndScalesMonomials_torus (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hCF : BallAppending.CubeProperties k) (hK : PreservationProperties k)
    (hT : TorusPresentationProperties k) (hCh : ChainProperties k) (hTC : TorusActsOnCube k)
    (hS : IsBallLocalization A B i T N s V C c J') {z : Subalgebra k B.K}
    (hz : z ∈ C.X) {y : Subalgebra k A.K} (hy : y ∈ V) (hzy : Dominates z (y.map i)) :
    KeepsAndScalesMonomials i A.boundaryIdeal T y c.tor.τ := by
  obtain ⟨g0, ⟨hg0y, hg0ne, -⟩, hAy, -, -, -, -, R0, hR0, RA, hRA, hzR0, hR0RA, hyRA, hg0⟩ :=
    exists_boundaryIdeal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
  have htor : c.tor = B.c.tor := hT.congr (hS.loc.G_eq ▸ c.isTor) B.c.isTor
  obtain ⟨h1, h2, s0, -, h3⟩ := hTC A B i Unit (fun _ => T) (fun _ => N) hS.cube
  have hyN : y ∈ normalizedBlowup A.space s := hS.op.1 hy
  have hEqv := (hCh.isEquivariant_and_blowup_of_isStable A.c A.F.var A.F.inv ⟨hS.st.1.1, hS.st.1.2.1, hS.st.2⟩).2
  have hkeep : Preserves A.c.tor.τ y := hEqv y hyN _ (Or.inl rfl)
  have hpt : IsPoint y := isPoint_of_mem_of_isNormalSeparatedVariety hV (isNormalSeparatedVariety_normalizedBlowup hN hS) hyN
  have hkπ : Preserves A.c.tor.τ (A.F.π RA) := (hT.invIdl_iff A.c.isTor A.F.inv A.F.idl).1 A.F.πinv RA hRA
  have hc : HasCoeffsIn (spanIn y {g0}) (A.c.tor.τ g0) := by
    have := hkπ g0 (by rw [hg0]; exact subset_spanIn rfl)
    rw [hg0] at this
    exact hasCoeffsIn_mono (spanIn_subset_spanIn_of_le hyRA.1 subset_spanIn) this
  have hsc := isUnitMultiple_of_mem_monomials hK A.boundaryIdeal y A.c.tor.τ A.c.tor.id0 hpt hkeep hAy hg0y hg0ne hc
  rw [htor]
  refine ⟨fun f hf => ?_, fun m hm => h2 y m (hsc m hm), isUnitMultiple_bot_of_expansion_eq_C_mul_one_add_X (h3 ())⟩
  have := h1 f y.toSubring.toAddSubgroup (hkeep f hf)
  intro d
  have hd := this d
  rw [Subalgebra.coe_map]
  exact hd

theorem keepsAndScalesMonomials_of_mem_presentationsAt (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hCF : BallAppending.CubeProperties k) (hK : PreservationProperties k)
    (hIc : IntegralClosureProperties k) (hCh : ChainProperties k)
    (hS : IsBallLocalization A B i T N s V C c J') {z : Subalgebra k B.K}
    (hz : z ∈ C.X) {y : Subalgebra k A.K} (hy : y ∈ V) (hzy : Dominates z (y.map i))
    {m' : PresentationFamily C.X} (hm' : m' ∈ c.M) {p : LocalPresentation k B.K} (hp : p ∈ m'.presentationsAt z) :
    KeepsAndScalesMonomials i A.boundaryIdeal T y p.τ := by
  obtain ⟨g0, ⟨hg0y, hg0ne, -⟩, hAy, -, -, -, -, R0, hR0, RA, hRA, hzR0, hR0RA, hyRA, hg0⟩ :=
    exists_boundaryIdeal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
  obtain ⟨mB, hmB, hrel⟩ := exists_mem_of_forall₂_of_mem_right hS.loc.lifts m' hm'
  have hpB : p ∈ mB.presentationsAt R0 := by
    rw [← hCh.at_dom mB B.F.var hR0 (isLocalSubalgebra_of_mem_of_isNormalSeparatedVariety hB hV C.var hz) hzR0, ← hrel z hz]; exact hp
  obtain ⟨mA, hmA, hrelA⟩ := exists_mem_of_forall₂_of_mem_right hS.cube.lifts mB hmB
  obtain ⟨p₀, hp₀, hind, hfix⟩ := (hrelA R0 hR0).1 p hpB
  have hR0l : BirationalSubalgebras.IsLocalSubalgebra R0 := isLocalSubalgebra_of_mem_of_isNormalSeparatedVariety hB hV B.F.var hR0
  have hyN : y ∈ normalizedBlowup A.space s := hS.op.1 hy
  have hyl : BirationalSubalgebras.IsLocalSubalgebra y := isLocalSubalgebra_of_mem_of_isNormalSeparatedVariety hB hV (isNormalSeparatedVariety_normalizedBlowup hN hS) hyN
  rw [hCh.at_dom mA A.F.var hRA (isLocalSubalgebra_comap i hR0l) (dominates_comap_of_dominates_map i hR0RA)] at hp₀
  have hp₀y : p₀ ∈ mA.presentationsAt y := by rw [hCh.at_dom mA A.F.var hRA hyl hyRA]; exact hp₀
  have hEqv := (hCh.isEquivariant_and_blowup_of_isStable A.c A.F.var A.F.inv ⟨hS.st.1.1, hS.st.1.2.1, hS.st.2⟩).2
  have hkeep : Preserves p₀.τ y := hEqv y hyN _ (Or.inr ⟨mA, hmA, hp₀y⟩)
  have hpt : IsPoint y := isPoint_of_mem_of_isNormalSeparatedVariety hV (isNormalSeparatedVariety_normalizedBlowup hN hS) hyN
  have hc : HasCoeffsIn (spanIn y {g0}) (p₀.τ g0) := by
    have hst := A.c.πst mA hmA RA hRA p₀ hp₀ g0
      (by rw [hI.pull_self A.F.var A.F.idl hRA, hg0]; exact subset_spanIn rfl)
    rw [hI.pull_self A.F.var A.F.idl hRA, hg0] at hst
    have hN' : IsNormal y := (hB.pt hpt).2.1
    have h' : spanIn RA {g0} ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal y {g0} := by
      rw [hIc.princ hN']; exact spanIn_subset_spanIn_of_le hyRA.1 subset_spanIn
    have h'' := hIc.mono hyRA.1 h'
    rw [hIc.princ hN'] at h''
    exact hasCoeffsIn_mono h'' hst
  have hsc := isUnitMultiple_of_mem_monomials hK A.boundaryIdeal y p₀.τ p₀.id0 hpt hkeep hAy hg0y hg0ne hc
  exact ⟨fun f hf => hasCoeffsIn_map_expansion_of_inducesPresentation hind (hkeep f hf), fun m hm => isUnitMultiple_map_of_inducesPresentation hind (hsc m hm),
    isUnitMultiple_bot_of_expansion_eq_C (hfix ())⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions

end TorusMonomialScaling

section PthPowerGeneration

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem generatesOverPthPowers_of_range_eq {ι ι' : Type} {x : ι → K} {x' : ι' → K} (h : Set.range x = Set.range x')
    (hs : GeneratesOverPthPowers k x) : GeneratesOverPthPowers k x' := by
  unfold GeneratesOverPthPowers at hs ⊢; rw [← h]; exact hs

theorem isAlgIndepGenerators_of_adjoin_eq_top (i : K →ₐ[k] K') (T : K') (hind : AlgebraicIndependent i.fieldRange (fun _ : Unit => T))
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range (fun _ : Unit => T)) = ⊤) : IsAlgIndepGenerators i ![T] := by
  have hv : (![T] : Fin 1 → K') = (fun _ : Unit => T) ∘ (fun _ : Fin 1 => ()) := by
    funext j; simp
  have hsurj : Function.Surjective (fun _ : Fin 1 => ()) := fun _ => ⟨0, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [hv]; exact hind.comp _ (Function.injective_of_subsingleton _)
  · rw [hv, hsurj.range_comp]; exact hgen

theorem generatesOverPthPowers_sumElim_of_isAlgIndepGenerators (hBallTranslationProperties : BallTranslationProperties k) (i : K →ₐ[k] K') (T : K') (hvars : IsAlgIndepGenerators i ![T]) {σ : Type} (x : σ → K)
    (hsep : GeneratesOverPthPowers k x) {N : ℕ} (e : Fin N ≃ σ) :
    GeneratesOverPthPowers k (Sum.elim (fun a => i (x (e a))) (fun _ : Unit => T)) := by
  refine generatesOverPthPowers_of_range_eq ?_ (hBallTranslationProperties.sep i T x hvars hsep)
  rw [Set.Sum.elim_range, Set.Sum.elim_range]
  congr 1
  exact (e.surjective.range_comp (fun a => i (x a))).symm

theorem seriesCommute_of_isBallTranslation (hA : PowerSeriesMapProperties k) (hCB : CommutesWithBall k) (hBallTranslationProperties : BallTranslationProperties k) (i : K →ₐ[k] K') (π : IdealSheaf k K) (T : K')
    (y : Subalgebra k K) (z : Subalgebra k K') (hyz : y.map i ≤ z) (hTz : T ∈ z) (hT0 : T ≠ 0)
    (hvars : IsAlgIndepGenerators i ![T]) {σ : Type} [Fintype σ] {x : σ → K} {ε : σ → Bool} {τ₀ : PowerSeriesHom k K σ}
    (hL : IsLogCoordinateSystem π y x ε τ₀) (q : LocalPresentation k K') (e : Fin q.N ≃ σ) (hq : IsBallTranslation i x ε T q e)
    {σ' : Type} [Finite σ'] (τ : PowerSeriesHom k K' σ') (hτ : IsConstantCoeffSection τ) (hG : KeepsAndScalesMonomials i π T y τ) :
    SeriesCommute z τ q.τ := by
  have hfix : q.τ T = C T := by have := q.apply_radius; rw [hq.1] at this; exact this
  refine hCB (y.map i) z τ q.τ (fun a => i (x (e a))) (fun a => ε (e a)) (fun _ : Unit => T) T hτ q.id0 hyz
    (generatesOverPthPowers_sumElim_of_isAlgIndepGenerators hBallTranslationProperties i T hvars x hL.sep e) hq.2 (fun _ => hfix) hTz hT0 ?_ ?_ (fun _ => hG.2.2)
    (isUnitMultiple_mono bot_le (let ⟨u, hu, h1, h2⟩ := hG.2.2; ⟨u, fun d => mem_of_mem_primeSubfield_bot _ (hu d), h1, h2⟩))
  · intro f hf d hd
    obtain ⟨f', hf', rfl⟩ := Subalgebra.mem_map.1 hf
    rw [hBallTranslationProperties.coef i T x ε τ₀ q e hL.move hL.tr hL.sep hq f' d]
    have hdeg : Finsupp.degree d ≠ 0 := by
      intro h0; exact hd ((Finsupp.degree_eq_zero_iff d).1 h0)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hdeg
    refine ⟨T ^ n * i (coeff (Finsupp.equivMapDomain e d) (τ₀ f')),
      z.mul_mem (z.pow_mem hTz n) (hyz (Subalgebra.mem_map.2 ⟨_, hL.keeps f' hf' _, rfl⟩)), ?_⟩
    rw [hn, pow_succ]; ring
  · intro a
    have hm := hL.mem (e a)
    split_ifs with h
    · rw [if_pos h] at hm
      obtain ⟨m, hm1, m', hm2, hx⟩ := hm
      rw [hx, map_div₀]
      exact isUnitMultiple_div hA τ (hG.2.1 m hm1) (hG.2.1 m' hm2) ((map_ne_zero i).2 hm2.2.1)
    · rw [if_neg h] at hm
      exact hG.1 _ hm
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions

end PthPowerGeneration

section WordExpansion

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem spanIn_singleton_one (R : Subalgebra k K) : spanIn R {1} = (R : Set K) := by
  ext x
  rw [mem_spanIn_singleton_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [mul_one]
    exact hr
  · intro hx
    exact ⟨x, hx, (mul_one x).symm⟩

theorem isUnitMultiple_map_of_isBallTranslation (hBallTranslationProperties : BallTranslationProperties k) (i : K →ₐ[k] K') (π : IdealSheaf k K) (T : K') (y : Subalgebra k K)
    (z : Subalgebra k K') (hyz : y.map i ≤ z) (hTz : T ∈ z) {σ : Type} [Fintype σ] {x : σ → K}
    {ε : σ → Bool} {τ₀ : PowerSeriesHom k K σ} (hL : IsLogCoordinateSystem π y x ε τ₀) (q : LocalPresentation k K') (e : Fin q.N ≃ σ)
    (hq : IsBallTranslation i x ε T q e) {g : K} (hg : IsUnitMultiple y τ₀ g) : IsUnitMultiple z q.τ (i g) := by
  obtain ⟨u, hu, hu1, hτ⟩ := hg
  obtain ⟨u', hcu⟩ : ∃ u' : MvPowerSeries (Fin q.N) K', ∀ d,
      coeff d u' = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) u) :=
    ⟨fun d => _, fun d => rfl⟩
  refine ⟨u', fun d => by
    rw [hcu]
    exact z.mul_mem (z.pow_mem hTz _) (hyz (Subalgebra.mem_map.2 ⟨_, hu _, rfl⟩)), ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, hcu, Finsupp.equivMapDomain_zero,
      coeff_zero_eq_constantCoeff_apply, hu1, map_one]
    simp
  · ext d
    rw [hBallTranslationProperties.coef i T x ε τ₀ q e hL.move hL.tr hL.sep hq g d, hτ, coeff_C_mul, coeff_C_mul, hcu,
      map_mul]
    ring

theorem preserves_of_isBallPresentationAt (hA : PowerSeriesMapProperties k) {i : K →ₐ[k] K'} {π : IdealSheaf k K} {V : BirationalSpace k K} {T : K'}
    {z : Subalgebra k K'}
    {q : LocalPresentation k K'} (hq : IsBallPresentationAt i π V ![T] T z q)
    (hkeep : ∀ y ∈ V, Dominates z (y.map i) → ∀ p, IsBallPresentation i π y ![T] T p → Preserves p.τ z) :
    Preserves q.τ z := by
  obtain ⟨-, R, hR, hzR, p'', hp'', c, hc, hrep⟩ := hq
  have hk := hkeep R hR hzR p'' hp''
  intro f hf
  rw [hrep f]
  have h1 : HasCoeffsIn (spanIn z {1}) (p''.τ f) := by
    rw [spanIn_singleton_one]
    exact hk f hf
  have h2 := hA.coefIn_subst (S := {1}) (fun a => hc.1 a) h1
  rwa [spanIn_singleton_one] at h2

theorem coeff_inl_compExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K)
    (f : K) (s : σ₁) :
    coeff (Finsupp.single (Sum.inl s) 1) (compExpansion τ₁ τ₂ f) =
      coeff (Finsupp.single s 1) (τ₁ (constantCoeff (τ₂ f))) := by
  classical
  have h1 : (Finsupp.sumFinsuppEquivProdFinsupp
      (Finsupp.single (Sum.inl s : σ₁ ⊕ σ₂) 1)).1 = Finsupp.single s 1 := by
    ext t
    rw [Finsupp.fst_sumFinsuppEquivProdFinsupp]
    simp [Finsupp.single_apply]
  have h2 : (Finsupp.sumFinsuppEquivProdFinsupp
      (Finsupp.single (Sum.inl s : σ₁ ⊕ σ₂) 1)).2 = 0 := by
    ext t
    rw [Finsupp.snd_sumFinsuppEquivProdFinsupp]
    simp [Finsupp.single_apply]
  show coeff _ (τ₁ (coeff _ (τ₂ f))) = _
  rw [h1, h2, coeff_zero_eq_constantCoeff_apply]

theorem coeff_inr_compExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K)
    (h1m : IsConstantCoeffSection τ₁) (f : K) (t : σ₂) :
    coeff (Finsupp.single (Sum.inr t) 1) (compExpansion τ₁ τ₂ f) = coeff (Finsupp.single t 1) (τ₂ f) := by
  classical
  have h1 : (Finsupp.sumFinsuppEquivProdFinsupp
      (Finsupp.single (Sum.inr t : σ₁ ⊕ σ₂) 1)).1 = 0 := by
    ext a
    rw [Finsupp.fst_sumFinsuppEquivProdFinsupp]
    simp [Finsupp.single_apply]
  have h2 : (Finsupp.sumFinsuppEquivProdFinsupp
      (Finsupp.single (Sum.inr t : σ₁ ⊕ σ₂) 1)).2 = Finsupp.single t 1 := by
    ext a
    rw [Finsupp.snd_sumFinsuppEquivProdFinsupp]
    simp [Finsupp.single_apply]
  show coeff _ (τ₁ (coeff _ (τ₂ f))) = _
  rw [h1, h2, coeff_zero_eq_constantCoeff_apply, h1m]

theorem constantCoeff_compExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K)
    (h1m : IsConstantCoeffSection τ₁) (h2m : IsConstantCoeffSection τ₂) (f : K) : constantCoeff (compExpansion τ₁ τ₂ f) = f := by
  have h : (Finsupp.sumFinsuppEquivProdFinsupp (0 : (σ₁ ⊕ σ₂) →₀ ℕ)) = (0, 0) := by
    ext a <;> simp
  rw [← coeff_zero_eq_constantCoeff_apply]
  show coeff _ (τ₁ (coeff _ (τ₂ f))) = _
  rw [h]
  simp only [coeff_zero_eq_constantCoeff_apply]
  rw [h2m, h1m]

def wordTorusVar (t q : LocalPresentation k K) (s : Fin t.N) : (wordExpansion [t, q]).σ := Sum.inl s

def wordBallVar (t q : LocalPresentation k K) (a : Fin q.N) : (wordExpansion [t, q]).σ := Sum.inr (Sum.inl a)

theorem coeff_wordTorusVar_wordExpansion (t q : LocalPresentation k K) (f : K) (s : Fin t.N) :
    coeff (Finsupp.single (wordTorusVar t q s) 1) ((wordExpansion [t, q]).τ f) =
      coeff (Finsupp.single s 1) (t.τ f) := by
  refine (coeff_inl_compExpansion (K := K) t.τ (wordExpansion [q]).τ f s).trans ?_
  congr 2
  show constantCoeff (compExpansion q.τ (wordExpansion []).τ f) = f
  exact constantCoeff_compExpansion _ _ q.id0 (fun g => by show constantCoeff (C g) = g; simp) f

theorem coeff_wordBallVar_wordExpansion (t q : LocalPresentation k K) (f : K) (a : Fin q.N) :
    coeff (Finsupp.single (wordBallVar t q a) 1) ((wordExpansion [t, q]).τ f) =
      coeff (Finsupp.single a 1) (q.τ f) := by
  refine (coeff_inr_compExpansion (K := K) t.τ (wordExpansion [q]).τ t.id0 f (Sum.inl a : (wordExpansion [q]).σ)).trans ?_
  exact (coeff_inl_compExpansion (K := K) q.τ (wordExpansion []).τ f a).trans (by congr 2)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions

end WordExpansion

section LogJacobian

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]
variable {K : Type u} [Field K] [Algebra k K]

theorem isUnitIn_pow {z : Subalgebra k K} {T : K} (hT : IsUnitIn z T) (n : ℕ) : IsUnitIn z (T ^ n) := by
  refine ⟨z.pow_mem hT.1 n, pow_ne_zero n hT.2.1, ?_⟩
  rw [← inv_pow]
  exact z.pow_mem hT.2.2 n

theorem isUnitIn_det_logJacobian_wordExpansion {σ : Type} [Fintype σ] [DecidableEq σ] (t q : LocalPresentation k K) (e : Fin q.N ≃ σ) (x' : σ → K)
    (ε : σ → Bool) (T : K) (z : Subalgebra k K) (s0 : Fin t.N) (hT : IsUnitIn z T) (hx0 : ∀ j, ε j = true → x' j ≠ 0)
    (hq : Translates q.τ (fun a => x' (e a)) (fun a => ε (e a)) X T) (hqT : q.τ T = C T)
    (htT : t.τ T = C T * (1 + X s0)) (τ : K → MvPowerSeries (wordExpansion [t, q]).σ K) (hτ : ∀ f, τ f = (wordExpansion [t, q]).τ f) :
    IsUnitIn z (Matrix.det (Matrix.of fun (r l : σ ⊕ Unit) =>
      coeff (Finsupp.single ((Sum.elim (fun j => wordBallVar t q (e.symm j))
        (fun _ => wordTorusVar t q s0)) l) 1)
      (if Sum.elim ε (fun _ => true) r then C ((Sum.elim x' (fun _ => T)) r)⁻¹ * τ ((Sum.elim x' (fun _ => T)) r)
        else τ ((Sum.elim x' (fun _ => T)) r)))) := by
  set M := (Matrix.of fun (r l : σ ⊕ Unit) =>
      coeff (Finsupp.single ((Sum.elim (fun j => wordBallVar t q (e.symm j))
        (fun _ => wordTorusVar t q s0)) l) 1)
      (if Sum.elim ε (fun _ => true) r then C ((Sum.elim x' (fun _ => T)) r)⁻¹ * τ ((Sum.elim x' (fun _ => T)) r)
        else τ ((Sum.elim x' (fun _ => T)) r))) with hM
  have hqb : ∀ f a, coeff (Finsupp.single (wordBallVar t q a) 1) (τ f) = coeff (Finsupp.single a 1) (q.τ f) := by
    intro f a; rw [hτ]; exact coeff_wordBallVar_wordExpansion t q f a
  have htb : ∀ f s, coeff (Finsupp.single (wordTorusVar t q s) 1) (τ f) = coeff (Finsupp.single s 1) (t.τ f) := by
    intro f s; rw [hτ]; exact coeff_wordTorusVar_wordExpansion t q f s
  have hsne : ∀ a : Fin q.N, (Finsupp.single a 1 : Fin q.N →₀ ℕ) ≠ 0 :=
    fun a => Finsupp.single_ne_zero.2 one_ne_zero
  have h21 : M.toBlocks₂₁ = 0 := by
    ext r j
    simp only [Matrix.toBlocks₂₁, hM, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, if_true, Matrix.zero_apply]
    rw [coeff_C_mul, hqb, hqT, coeff_C, if_neg (hsne _), mul_zero]
  have h22 : M.toBlocks₂₂ = 1 := by
    ext r l
    simp only [Matrix.toBlocks₂₂, hM, Matrix.of_apply, Sum.elim_inr, if_true, Matrix.one_apply_eq,
      Subsingleton.elim r l]
    rw [coeff_C_mul, htb, htT, coeff_C_mul, map_add, coeff_one,
      if_neg (Finsupp.single_ne_zero.2 one_ne_zero), coeff_X, if_pos rfl, zero_add, mul_one,
      inv_mul_cancel₀ hT.2.1]
  have h11 : M.toBlocks₁₁ = T • (1 : Matrix σ σ K) := by
    ext j j'
    show coeff (Finsupp.single (wordBallVar t q (e.symm j')) 1)
      (if ε j = true then C (x' j)⁻¹ * τ (x' j) else τ (x' j)) = (T • (1 : Matrix σ σ K)) j j'
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hqj := hq (e.symm j)
    simp only [Equiv.apply_symm_apply] at hqj
    have hX : coeff (Finsupp.single (e.symm j') 1) (X (e.symm j) : MvPowerSeries (Fin q.N) K) =
        if j = j' then 1 else 0 := by
      rw [coeff_X]
      by_cases h : j = j'
      · subst h; simp
      · rw [if_neg h, if_neg]
        intro h'
        exact h (e.symm.injective (Finsupp.single_left_injective one_ne_zero h').symm)
    have hc1 : coeff (Finsupp.single (e.symm j') 1) (1 : MvPowerSeries (Fin q.N) K) = 0 := by
      rw [coeff_one, if_neg (hsne _)]
    have hcC : coeff (Finsupp.single (e.symm j') 1) (C (x' j) : MvPowerSeries (Fin q.N) K) = 0 := by
      rw [coeff_C, if_neg (hsne _)]
    by_cases hε : ε j = true
    · rw [if_pos hε] at hqj ⊢
      rw [coeff_C_mul, hqb, hqj, coeff_C_mul, map_add, hc1, coeff_C_mul, hX, zero_add,
        ← mul_assoc, inv_mul_cancel₀ (hx0 j hε), one_mul]
    · rw [if_neg hε] at hqj ⊢
      rw [hqb, hqj, map_add, hcC, coeff_C_mul, hX, zero_add]
  rw [← Matrix.fromBlocks_toBlocks M, h21, h11, h22, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul,
    Matrix.det_one, Matrix.det_one, mul_one, mul_one]
  exact isUnitIn_pow hT _
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions

end LogJacobian
