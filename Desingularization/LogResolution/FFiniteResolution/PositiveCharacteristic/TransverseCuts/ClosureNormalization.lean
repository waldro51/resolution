module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictIdeal
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalizationAway

@[expose] public section

section ColonIdeal

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem exists_isUnitIn_mem_ideal_of_forall_dominates (hB : SubalgebraSpecProperties k) {A N C : Subalgebra k L} (hAN : A ≤ N)
    (hint : ∀ n ∈ N, IsIntegral A n) (hC : C ∈ spec A) (I : Ideal N)
    (hI : ∀ Q : Ideal N, Q.IsPrime → Dominates (localizationAt N Q) C → ¬ I ≤ Q) :
    ∃ m : A, IsUnitIn C (m : L) ∧ Subalgebra.inclusion hAN m ∈ I := by
  by_contra H
  push_neg at H
  have hAC := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hC
  obtain ⟨p, hp, hpu, -, -⟩ := hB.atPrime hAC hC
  letI : Algebra A N := (Subalgebra.inclusion hAN).toRingHom.toAlgebra
  haveI : Algebra.IsIntegral A N := ⟨fun n => by
    let g : N →ₐ[A] L :=
      { toFun := fun n => (n : L), map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
        map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
    exact (isIntegral_algHom_iff g Subtype.val_injective).1 (hint n n.2)⟩
  haveI := hp
  have hcomap : I.comap (algebraMap A N) ≤ p := by
    intro a ha
    rw [hpu]
    intro hu
    exact H a hu ha
  obtain ⟨Q, hIQ, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p I hcomap
  have hQm : ∀ a : A, Subalgebra.inclusion hAN a ∈ Q ↔ ¬ IsUnitIn C (a : L) := by
    intro a
    rw [← hpu, ← hQp, Ideal.mem_comap]
    rfl
  have hl := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hC).2
  have hfr : ∀ x ∈ C, ∃ a ∈ A, ∃ b ∈ A, IsUnitIn C b ∧ x = a / b ∧ x ∈ localizationAt N Q ∧
      IsUnitIn (localizationAt N Q) b := by
    intro x hx
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hl.2 x hx
    have hbQ : Subalgebra.inclusion hAN ⟨b, hb⟩ ∉ Q := fun h => (hQm ⟨b, hb⟩).1 h hbu
    have hbu' : IsUnitIn (localizationAt N Q) b := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.isUnitIn_localizationAt_iff hQ (Subalgebra.inclusion hAN ⟨b, hb⟩)).2 hbQ
    refine ⟨a, ha, b, hb, hbu, rfl, ?_, hbu'⟩
    rw [div_eq_mul_inv]
    exact (localizationAt N Q).mul_mem (Algebra.subset_adjoin (Or.inl (hAN ha))) hbu'.2.2
  refine hI Q hQ ⟨fun x hx => by obtain ⟨-, -, -, -, -, -, h, -⟩ := hfr x hx; exact h, fun x hx => ?_⟩ hIQ
  obtain ⟨a, ha, b, hb, hbu, rfl, hmem, hbu'⟩ := hfr x hx.1
  refine ⟨hmem, fun hu => ?_⟩
  have hau : ¬ IsUnitIn C a := fun h => hx.2 (by
    rw [div_eq_mul_inv]; exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mul h (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.inv hbu))
  have haQ : Subalgebra.inclusion hAN ⟨a, ha⟩ ∈ Q := (hQm ⟨a, ha⟩).2 hau
  have h2 : IsUnitIn (localizationAt N Q) (a / b * b) := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mul hu hbu'
  rw [div_mul_cancel₀ _ hbu.2.1] at h2
  exact (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.isUnitIn_localizationAt_iff hQ _).1 h2 haQ
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem spanIn_subset {L : Type u} [Field L] [Algebra k L] {R : Subalgebra k L} {S : Set L} (h : S ⊆ R) :
    spanIn R S ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => show (r : L) * x ∈ R; exact R.mul_mem r.2 hx

theorem spanIn_one {L : Type u} [Field L] [Algebra k L] (R : Subalgebra k L) :
    spanIn R {1} = (R : Set L) := by
  ext x
  constructor
  · exact fun hx => spanIn_subset (Set.singleton_subset_iff.2 R.one_mem) hx
  · intro hx
    have := mul_mem_spanIn (S := {1}) hx (Submodule.subset_span rfl)
    rwa [mul_one] at this

theorem preimageIdeal_of_not_le {X : BirationalSpace k K} {J' : IdealSheaf k K'} {R : Subalgebra k K} (hR : ¬ R ≤ ξ) :
    preimageIdeal X ρ J' R = (R : Set K) := by
  ext f
  constructor
  · exact fun hf => hf.1
  · exact fun hf => ⟨hf, fun _ _ _ hb => absurd hb.2.1 hR⟩

theorem exists_isUnitIn_not_isUnitIn_of_not_le {O R : Subalgebra k K} (hOξ : O ≤ ξ) (hl : IsLocalizationOf O R) (hR : ¬ R ≤ ξ) :
    ∃ b ∈ O, IsUnitIn R b ∧ ¬ IsUnitIn ξ b := by
  by_contra H
  push_neg at H
  apply hR
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hl.2 x hx
  have hbξ := H b hb hbu
  rw [div_eq_mul_inv]
  exact ξ.mul_mem (hOξ ha) hbξ.2.2

theorem exists_residue_eq_mul_of_isUnitIn (hρ : IsResidueMap ξ ρ) {O R : Subalgebra k K} (hRξ : R ≤ ξ) (hl : IsLocalizationOf O R) {m : K'}
    (hmu : IsUnitIn (residueImage ρ R) m) : ∃ t c : ξ, (t : K) ∈ O ∧ (c : K) ∈ O ∧ IsUnitIn R (t : K) ∧ ρ t = m * ρ c := by
  obtain ⟨r, hr, hre⟩ := mem_map.1 hmu.2.2
  obtain ⟨c, hc, t, ht, htu, hrct⟩ := hl.2 r hr
  let t' : ξ := ⟨t, hRξ (hl.1 ht)⟩
  let c' : ξ := ⟨c, hRξ (hl.1 hc)⟩
  have e : r * t' = c' := Subtype.ext (by
    show (r : K) * t = c
    rw [hrct]; field_simp [htu.2.1])
  have e2 : ρ r * ρ t' = ρ c' := by rw [← map_mul, e]
  rw [hre] at e2
  refine ⟨t', c', ht, hc, htu, ?_⟩
  rw [← e2, ← mul_assoc, mul_inv_cancel₀ hmu.2.1, one_mul]

def colonIdeal {L : Type u} [Field L] [Algebra k L] (N : Subalgebra k L) (T : Set L) (y : L) : Ideal N where
  carrier := {n | (n : L) * y ∈ spanIn N T}
  add_mem' {a b} ha hb := by
    show ((a : L) + b) * y ∈ spanIn N T
    rw [add_mul]; exact (Submodule.span N T).add_mem ha hb
  zero_mem' := by
    show (0 : L) * y ∈ spanIn N T
    rw [zero_mul]; exact (Submodule.span N T).zero_mem
  smul_mem' c x hx := by
    show ((c : L) * x) * y ∈ spanIn N T
    rw [mul_assoc]; exact mul_mem_spanIn c.2 hx

end

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties

end ColonIdeal

section PreimageIdealCoherence

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem isGeneratedOn_preimageIdeal (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizationFinite k) (hρ : IsResidueMap ξ ρ)
    {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) (hξX : ξ ∈ X) {O : Subalgebra k K} (hO : GlobalPresentations.IsAffineChart O)
    (hOX : spec O ⊆ X) (hOξ : O ≤ ξ) (J' : IdealSheaf k K') (hJ : IsCoherentIdeal (restrictSpace X ρ) J') :
    IsGeneratedOn O (preimageIdeal X ρ J') {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sectionsOnChart (GlobalPresentations.normalization (residueImage ρ O)) J'} := by
  have hNc := (mem_spec_and_isAffineChart_normalization_map hV hN hρ hX hξX hO hOX hOξ).2
  have hiff := mem_spec_normalization_residueImage_iff hB hV hN hρ hX hξX hO hOX hOξ
  have hNX : spec (GlobalPresentations.normalization (residueImage ρ O)) ⊆ restrictSpace X ρ := fun R' h => ((hiff R').1 h).1
  obtain ⟨T, -, hTN, -, hTe⟩ := hJ _ hNc hNX
  have hsec : sectionsOnChart (GlobalPresentations.normalization (residueImage ρ O)) J' = spanIn (GlobalPresentations.normalization (residueImage ρ O)) T :=
    (hI.sec_gen ⟨hTN, hTe⟩).1
  refine ⟨fun f hf => hf.1, fun R hRO => ?_⟩
  have hRl := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hRO
  have hS0R : {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sectionsOnChart (GlobalPresentations.normalization (residueImage ρ O)) J'} ⊆ (R : Set K) :=
    fun f hf => hRl.2.1 hf.1
  by_cases hRξ : R ≤ ξ
  swap
  · rw [preimageIdeal_of_not_le hRξ]
    ext x
    constructor
    · intro hx
      obtain ⟨b, hbO, hbu, hbξ⟩ := exists_isUnitIn_not_isUnitIn_of_not_le hOξ hRl.2 hRξ
      have hbS : b ∈ {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sectionsOnChart (GlobalPresentations.normalization (residueImage ρ O)) J'} := by
        refine ⟨hbO, fun h => ?_⟩
        have : ρ ⟨b, h⟩ = 0 := (hρ.2 _).2 hbξ
        rw [this, hsec]
        exact (Submodule.span _ T).zero_mem
      have := mul_mem_spanIn (R.mul_mem hx hbu.2.2) (Submodule.subset_span hbS)
      rwa [mul_assoc, inv_mul_cancel₀ hbu.2.1, mul_one] at this
    · exact fun hx => spanIn_subset hS0R hx
  ext x
  constructor
  · rintro ⟨hxR, hx'⟩
    obtain ⟨a, haO, s, hsO, hsu, rfl⟩ := hRl.2.2 _ hxR
    let a' : ξ := ⟨a, hOξ haO⟩
    let s' : ξ := ⟨s, hOξ hsO⟩
    have hxξ : a / s ∈ ξ := hRξ hxR
    have haJ : ∀ R' ∈ spec (GlobalPresentations.normalization (residueImage ρ O)), LiesOverInClosure X ρ R' R → ρ a' ∈ spanIn R' T := by
      intro R' hR'N hb
      have h1 := hx' hxξ R' ((hiff R').1 hR'N).1 hb
      rw [hTe R' hR'N] at h1
      have e : ρ a' = ρ s' * ρ ⟨a / s, hxξ⟩ := by
        rw [← map_mul]
        congr 1
        apply Subtype.ext
        show a = s * (a / s)
        field_simp [hsu.2.1]
      rw [e]
      exact mul_mem_spanIn (hb.2.2.1 (apply_mem_map s' (hRl.2.1 hsO))) h1
    obtain ⟨m, hmu, hmI⟩ := exists_isUnitIn_mem_ideal_of_forall_dominates hB (le_normalization hB (residueImage ρ O)) (fun n hn => (mem_normalization_iff hB).1 hn)
      (map_mem_spec_map hρ hRξ hRO) (colonIdeal _ T (ρ a')) (by
        intro Q hQ hd hIQ
        have hR'N : localizationAt (GlobalPresentations.normalization (residueImage ρ O)) Q ∈ spec (GlobalPresentations.normalization (residueImage ρ O)) := ⟨Q, hQ, rfl⟩
        have h1 := haJ _ hR'N ⟨hOX hRO, hRξ, hd⟩
        obtain ⟨b, hbN, hbu, hbm⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spanIn_iff_of_isLocalizationOf (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isLocalizationOf_localizationAt hQ)).1 h1
        have hbI : (⟨b, hbN⟩ : GlobalPresentations.normalization (residueImage ρ O)) ∈ colonIdeal _ T (ρ a') := hbm
        exact (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.isUnitIn_localizationAt_iff hQ ⟨b, hbN⟩).1 hbu (hIQ hbI))
    have hmI' : (m : K') * ρ a' ∈ spanIn (GlobalPresentations.normalization (residueImage ρ O)) T := hmI
    obtain ⟨t, c, htO, hcO, htu, hte⟩ := exists_residue_eq_mul_of_isUnitIn hρ hRξ hRl.2 hmu
    have htS : (t : K) * a ∈ {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sectionsOnChart (GlobalPresentations.normalization (residueImage ρ O)) J'} := by
      refine ⟨O.mul_mem htO haO, fun h => ?_⟩
      have e : ρ ⟨(t : K) * a, h⟩ = ρ t * ρ a' := by rw [← map_mul]; rfl
      have e2 : ρ t * ρ a' = ρ c * ((m : K') * ρ a') := by rw [hte]; ring
      rw [e, e2, hsec]
      exact mul_mem_spanIn (le_normalization hB _ (apply_mem_map c hcO)) hmI'
    have hts : IsUnitIn R ((t : K) * s) := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mul htu hsu
    have := mul_mem_spanIn hts.2.2 (Submodule.subset_span htS)
    have e : ((t : K) * s)⁻¹ * ((t : K) * a) = a / s := by
      field_simp [htu.2.1, hsu.2.1]
    rwa [e] at this
  · intro hx
    refine ⟨spanIn_subset hS0R hx, fun h R' hR' hb => ?_⟩
    have hR'N := (hiff R').2 ⟨hR', R, hRO, hb⟩
    rw [hTe R' hR'N]
    have hsub : residueImageSet ρ {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sectionsOnChart (GlobalPresentations.normalization (residueImage ρ O)) J'} ⊆
        spanIn R' T := by
      rintro z ⟨f, hf, rfl⟩
      rw [← hTe R' hR'N]
      exact (hf.2 f.2).2 R' hR'N
    obtain ⟨_, hz⟩ := exists_residue_mem_spanIn_of_mem_spanIn hRξ hb.2.2.1 (fun f hf => hOξ hf.1) hsub hx
    exact hz

theorem isCoherentIdeal_preimageIdeal (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizationFinite k) (hρ : IsResidueMap ξ ρ)
    {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) (hξX : ξ ∈ X) (J' : IdealSheaf k K') (hJ : IsCoherentIdeal (restrictSpace X ρ) J') :
    IsCoherentIdeal X (preimageIdeal X ρ J') := by
  apply hI.loc
  intro R hR
  by_cases hRξ : R ≤ ξ
  · obtain ⟨O, hO, hRO, hOX⟩ := hV.pt hX hR
    have hOξ : O ≤ ξ := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hRO).trans hRξ
    refine ⟨O, _, hO, hRO, isGeneratedOn_preimageIdeal hB hV hI hN hρ hX hξX hO hOX hOξ J' hJ, ?_⟩
    have hcN := mem_spec_and_isAffineChart_normalization_map hV hN hρ hX hξX hO hOX hOξ
    have hiff := mem_spec_normalization_residueImage_iff hB hV hN hρ hX hξX hO hOX hOξ
    have hNX : spec (GlobalPresentations.normalization (residueImage ρ O)) ⊆ restrictSpace X ρ := fun R' h => ((hiff R').1 h).1
    obtain ⟨T, -, hTN, ⟨t, htT, ht0⟩, hTe⟩ := hJ _ hcN.2 hNX
    have hsec : sectionsOnChart (GlobalPresentations.normalization (residueImage ρ O)) J' = spanIn (GlobalPresentations.normalization (residueImage ρ O)) T :=
      (hI.sec_gen ⟨hTN, hTe⟩).1
    obtain ⟨a', ha', b', hb', hb0, hab⟩ := isFractionField_map hρ hcN.1 t
    have ha'S : a' ∈ spanIn (GlobalPresentations.normalization (residueImage ρ O)) T := by
      have := mul_mem_spanIn (le_normalization hB _ hb') (Submodule.subset_span htT : t ∈ spanIn _ T)
      rwa [hab, mul_div_cancel₀ _ hb0] at this
    obtain ⟨f, hfO, rfl⟩ := mem_map.1 ha'
    refine ⟨f, ⟨hfO, fun h => ?_⟩, fun hf0 => ?_⟩
    · rw [hsec]; exact ha'S
    · have : f = 0 := Subtype.ext hf0
      rw [this, map_zero, zero_div] at hab
      exact ht0 hab
  · have hne : ξ ≠ ⊤ := fun h => hRξ (h ▸ le_top)
    obtain ⟨-, hop⟩ := hI.closure hX hξX hne
    obtain ⟨A, hA, hRA, hAsub⟩ := hop.2 R ⟨hR, hRξ⟩
    refine ⟨A, {1}, hA, hRA, ⟨Set.singleton_subset_iff.2 A.one_mem, fun R₁ hR₁ => ?_⟩, 1, rfl, one_ne_zero⟩
    rw [preimageIdeal_of_not_le (hAsub hR₁).2, spanIn_one]

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties

end PreimageIdealCoherence

section ClosureNormalization

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

theorem closureNormalizationProperties_of_normalizationFinite {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k)
    (hN : NormalizationFinite k) : ClosureNormalizationProperties k := by
  intro K K' _ _ _ _ X ξ ρ hX hξX hρ
  refine ⟨isNormalSeparatedVariety_restrictSpace hB hV hN hρ hX hξX,
    fun R' R₁ R₂ hR' h1 h2 => liesOverInClosure_unique hV hρ hX hR' h1 h2,
    fun R hR hRξ => isLocalSubalgebra_and_isEssentiallyFiniteType_residueImage hB hV hρ hX hξX R hR hRξ,
    fun O hO hOX hOξ => ?_,
    fun J R' R hR' hb => restrictIdeal_eq_spanIn hV hρ hX J hR' hb,
    fun J' hJ => ⟨isCoherentIdeal_preimageIdeal hB hV hI hN hρ hX hξX J' hJ,
      fun O hO hOX hOξ => isGeneratedOn_preimageIdeal hB hV hI hN hρ hX hξX hO hOX hOξ J' hJ⟩⟩
  have hc := mem_spec_and_isAffineChart_normalization_map hV hN hρ hX hξX hO hOX hOξ
  exact ⟨hc.1, hc.2, mem_spec_normalization_residueImage_iff hB hV hN hρ hX hξX hO hOX hOξ,
    fun J S hG => isGeneratedOn_restrictIdeal hB hV hN hρ hX hξX hO hOX hOξ J S hG⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

theorem closureNormalizationProperties_of_normalizationFinite {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k)
    (hV : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.VarietyProperties k) (hI : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealSheafProperties k) (hN : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationFinite k) :
    ClosureNormalizationProperties k :=
  Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties.closureNormalizationProperties_of_normalizationFinite hB hV hI hN

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

end ClosureNormalization
