module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DualNumberDerivations
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisTheorems
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CotangentSpaceDerivations
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffSeriesDerivation
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DerivationCountBound

@[expose] public section

section PBasisDerivations

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
universe u

theorem exists_derivation_of_isPBasis {κ : Type u} [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] {d : ℕ} (w : Fin d → κ)
    (hw : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p w) (i : Fin d) :
    ∃ D : κ → κ, (∀ a b, D (a + b) = D a + D b) ∧ (∀ a b, D (a * b) = a * D b + b * D a) ∧
      ∀ l, D (w l) = if l = i then 1 else 0 := by
  classical
  obtain ⟨b, hb⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.kaehlerBasisOfPBasis p κ w hw
  refine ⟨fun a => b.coord i (KaehlerDifferential.D ℤ κ a), fun a c => ?_, fun a c => ?_, fun l => ?_⟩
  · simp only [map_add]
  · simp only [Derivation.leibniz, map_add, map_smul, smul_eq_mul]
  · simp only [← hb l, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate

end PBasisDerivations

section IndependentDerivations

open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate

universe u

section

variable {R : Type u} [CommRing R] [IsLocalRing R]

theorem exists_independent_derivations_of_isPBasis [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (E : Set R) (hE : E ⊆ maximalIdeal R)
    {d : ℕ} (w : Fin d → R) (hw : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (fun i => residue R (w i))) :
    ∃ (t : ℕ) (D : Fin (t + d) → R → ResidueField R),
      (∀ j a b, D j (a + b) = D j a + D j b) ∧
      (∀ j a b, D j (a * b) = residue R a * D j b + residue R b * D j a) ∧
      (∀ j, ∀ e ∈ E, D j e = 0) ∧
      (∀ a : Fin (t + d) → ResidueField R, (∀ f, ∑ j, a j * D j f = 0) → a = 0) ∧
      ∃ y : Fin t → R, Ideal.span (E ∪ Set.range y) = maximalIdeal R := by
  classical
  haveI : CharP (ResidueField R) p := charP_quotient_of_le_maximalIdeal p (maximalIdeal R) le_rfl
  obtain ⟨ψ, hadd, hmul, hψm, hsurj⟩ := exists_cotangentSpace_derivation_of_isPBasis p w hw
  let E' : Set (maximalIdeal R) := {x | (x : R) ∈ E}
  let V : Submodule (ResidueField R) (CotangentSpace R) :=
    Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' E')
  let b := Module.finBasis (ResidueField R) (CotangentSpace R ⧸ V)
  set t := Module.finrank (ResidueField R) (CotangentSpace R ⧸ V)
  have hsurjQ : ∀ q : CotangentSpace R ⧸ V,
      ∃ y : maximalIdeal R, V.mkQ ((maximalIdeal R).toCotangent y) = q := by
    intro q
    obtain ⟨x, rfl⟩ := V.mkQ_surjective q
    obtain ⟨y, rfl⟩ := (maximalIdeal R).toCotangent_surjective x
    exact ⟨y, rfl⟩
  choose y hy using fun j => hsurjQ (b j)
  have hy' : ∀ j, Submodule.Quotient.mk (p := V) ((maximalIdeal R).toCotangent (y j)) = b j := hy
  let lam : Fin t → (CotangentSpace R →ₗ[ResidueField R] ResidueField R) :=
    fun j => (b.coord j).comp V.mkQ
  have hder := fun i => exists_derivation_of_isPBasis p (fun i => residue R (w i)) hw i
  choose dd hda hdm hdw using hder
  have hd0 : ∀ i, dd i 0 = 0 := fun i => by simpa using hda i 0 0
  let Dv : Fin t → R → ResidueField R := fun j f => lam j (ψ f)
  let Dh : Fin d → R → ResidueField R := fun i f => dd i (residue R f)
  let D : Fin (t + d) → R → ResidueField R := Fin.addCases Dv Dh
  have hres0 : ∀ e ∈ maximalIdeal R, residue R e = 0 := fun e he => (residue_eq_zero_iff e).mpr he
  refine ⟨t, D, fun j a c => ?_, fun j a c => ?_, fun j e he => ?_, fun a ha => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun i => ?_) j
    · simp [D, Dv, hadd]
    · simp [D, Dh, hda]
  · refine Fin.addCases (fun j => ?_) (fun i => ?_) j
    · simp [D, Dv, hmul, smul_eq_mul]
    · simp [D, Dh, hdm]
  · refine Fin.addCases (fun j => ?_) (fun i => ?_) j
    · simp only [D, Fin.addCases_left, Dv]
      rw [show e = ((⟨e, hE he⟩ : maximalIdeal R) : R) from rfl, hψm]
      have hmem : (maximalIdeal R).toCotangent ⟨e, hE he⟩ ∈ V :=
        Submodule.subset_span ⟨⟨e, hE he⟩, he, rfl⟩
      have h0 : Submodule.Quotient.mk (p := V) ((maximalIdeal R).toCotangent ⟨e, hE he⟩) = 0 :=
        (Submodule.Quotient.mk_eq_zero V).mpr hmem
      simp [lam, h0]
    · simp only [D, Fin.addCases_right, Dh]
      rw [hres0 e (hE he)]
      exact hd0 i
  · have hsplit : ∀ f, ∑ j, a j * D j f =
        ∑ j : Fin t, a (Fin.castAdd d j) * Dv j f + ∑ i : Fin d, a (Fin.natAdd t i) * Dh i f := by
      intro f
      rw [Fin.sum_univ_add]
      simp [D]
    have hh : ∀ l, a (Fin.natAdd t l) = 0 := by
      intro l
      obtain ⟨f, hf, hψf⟩ := hsurj (residue R (w l))
      have h1 := ha f
      rw [hsplit] at h1
      simp only [Dv, Dh, hψf, map_zero, mul_zero, Finset.sum_const_zero, zero_add, hf, hdw] at h1
      simpa [Finset.sum_ite_eq', mul_ite] using h1
    have hv : ∀ l, a (Fin.castAdd d l) = 0 := by
      intro l
      have h1 := ha (y l)
      rw [hsplit] at h1
      simp only [Dv, Dh, hψm, hres0 _ (y l).2, hd0, mul_zero, Finset.sum_const_zero,
        add_zero] at h1
      simpa [lam, hy', Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply] using h1
    funext j
    refine Fin.addCases (fun j => ?_) (fun i => ?_) j
    · exact hv j
    · exact hh i
  · refine ⟨fun j => (y j : R), ?_⟩
    let S : Set (maximalIdeal R) := E' ∪ Set.range y
    have hspan : Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' S) = ⊤ := by
      rw [eq_top_iff]
      rintro x -
      set W := Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' S)
      have hVW : V ≤ W := Submodule.span_mono (Set.image_mono Set.subset_union_left)
      set q := V.mkQ x
      have hyW : ∀ j, (maximalIdeal R).toCotangent (y j) ∈ W := fun j =>
        Submodule.subset_span ⟨y j, Set.mem_union_right _ ⟨j, rfl⟩, rfl⟩
      let sm := ∑ j, (b.repr q j) • (maximalIdeal R).toCotangent (y j)
      have hsm : sm ∈ W := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hyW j)
      have hq : V.mkQ sm = q := by
        simp only [sm, map_sum, map_smul, hy]
        exact b.sum_repr q
      have hdiff : x - sm ∈ V := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hq]
        simp [q]
      have hx : x = (x - sm) + sm := by abel
      rw [hx]
      exact W.add_mem (hVW hdiff) hsm
    have h2 := (IsLocalRing.CotangentSpace.span_image_eq_top_iff (s := S)).mp hspan
    have h3 : Subtype.val '' S = E ∪ Set.range fun j => (y j : R) := by
      ext x
      constructor
      · rintro ⟨x, hx | ⟨j, rfl⟩, rfl⟩
        · exact Or.inl hx
        · exact Or.inr ⟨j, rfl⟩
      · rintro (hx | ⟨j, rfl⟩)
        · exact ⟨⟨x, hE hx⟩, Or.inl hx, rfl⟩
        · exact ⟨y j, Or.inr ⟨j, rfl⟩, rfl⟩
    rw [← h3]
    change Submodule.span R ((maximalIdeal R).subtype '' S) = maximalIdeal R
    rw [Submodule.span_image, h2, Submodule.map_subtype_top]

end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate

end IndependentDerivations

section ResiduePBasisLiftExistence

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

theorem exists_isResiduePBasisLift_isPBasis (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : BirationalSubalgebras.SubalgebraSpecProperties k) {K : Type u} [Field K] [Algebra k K]
    (z : Subalgebra k K) [IsLocalRing z] (hz : IsPoint z) :
    ∃ (d' : ℕ) (w : Fin d' → z), IsResiduePBasisLift z (fun i => (w i : K)) ∧
      Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis (ringExpChar K) (fun i => IsLocalRing.residue z (w i)) := by
  obtain ⟨-, -, -, -, -, -, hess⟩ := hB.pt hz
  have : Algebra.FiniteType z (IsLocalRing.ResidueField z) :=
    Algebra.FiniteType.of_surjective (Algebra.ofId z _) IsLocalRing.residue_surjective
  have : Algebra.EssFiniteType z (IsLocalRing.ResidueField z) := Algebra.EssFiniteType.of_finiteType _ _
  have : Algebra.EssFiniteType k (IsLocalRing.ResidueField z) := Algebra.EssFiniteType.comp k z _
  have hpk : 1 < ringExpChar k := Desingularization.LogResolution.FFiniteCharPos.pos
  have hKk : ringExpChar K = ringExpChar k := Desingularization.LogResolution.ringExpChar_eq_of_algebra k K
  have hκk : ringExpChar (IsLocalRing.ResidueField z) = ringExpChar k := Desingularization.LogResolution.ringExpChar_eq_of_algebra k _
  haveI : Fact (ringExpChar K).Prime := ⟨hKk ▸ (Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k hpk).1⟩
  haveI : CharP k (ringExpChar k) := (Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k hpk).2
  haveI : CharP (IsLocalRing.ResidueField z) (ringExpChar K) := by
    rw [hKk]; exact charP_of_injective_algebraMap (algebraMap k (IsLocalRing.ResidueField z)).injective _
  obtain ⟨d, hd⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.exists_trdeg_eq_natCast (k := k) (K := IsLocalRing.ResidueField z)
  obtain ⟨-, t, ht⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.pDegreeEqTrdegAddPDegree k _ d hd
  let L : (IsLocalRing.ResidueField z) → z := Function.surjInv IsLocalRing.residue_surjective
  have hL : ∀ x, IsLocalRing.residue z (L x) = x :=
    fun x => Function.surjInv_eq IsLocalRing.residue_surjective x
  have ht' : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis (ringExpChar K) t := by rw [hKk, ← hκk]; exact ht
  have e : (fun i => IsLocalRing.residue z (L (t i))) = t := funext fun i => hL (t i)
  refine ⟨d + Desingularization.LogResolution.FFiniteRings.PDegree.pDegree k, fun i => L (t i), ?_, by rw [e]; exact ht'⟩
  refine ExistsHomogeneousLogCoord.isResiduePBasisLift_of_isPBasis_residue z _ (fun i => (L (t i)).2) ?_
  have e' : (fun i => IsLocalRing.residue z ⟨(L (t i) : K), (L (t i)).2⟩) = t :=
    funext fun i => hL (t i)
  rw [e']; exact ht'

theorem charP_ringExpChar_and_prime {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K : Type u} [Field K] [Algebra k K]
    (z : Subalgebra k K) [IsLocalRing z] (σ : Type) :
    CharP z (ringExpChar K) ∧
      CharP (FractionRing (MvPowerSeries σ (IsLocalRing.ResidueField z))) (ringExpChar K) ∧
      (ringExpChar K).Prime := by
  have hpk : 1 < ringExpChar k := Desingularization.LogResolution.FFiniteCharPos.pos
  have hKk : ringExpChar K = ringExpChar k := Desingularization.LogResolution.ringExpChar_eq_of_algebra k K
  haveI : CharP k (ringExpChar k) := (Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k hpk).2
  have hz : CharP z (ringExpChar K) := by
    rw [hKk]; exact charP_of_injective_algebraMap (algebraMap k z).injective _
  haveI hκ : CharP (IsLocalRing.ResidueField z) (ringExpChar K) := by
    rw [hKk]; exact charP_of_injective_algebraMap (algebraMap k (IsLocalRing.ResidueField z)).injective _
  haveI hM : CharP (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ringExpChar K) :=
    charP_of_injective_algebraMap
      (algebraMap (IsLocalRing.ResidueField z) (MvPowerSeries σ (IsLocalRing.ResidueField z))).injective _
  refine ⟨hz, ?_, hKk ▸ (Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k hpk).1⟩
  exact charP_of_injective_algebraMap
    (IsFractionRing.injective (MvPowerSeries σ (IsLocalRing.ResidueField z))
      (FractionRing (MvPowerSeries σ (IsLocalRing.ResidueField z)))) _

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate

end ResiduePBasisLiftExistence

open MvPowerSeries IsLocalRing
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

namespace GoodnessDescendsFromGenericTranslate
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
section
variable {σ : Type} [Finite σ] {τ : PowerSeriesHom k K σ} {z ξ : Subalgebra k K} {π : IdealSheaf k K}

theorem DescentHypotheses.exists_isResiduePBasisLift_nonUnitsIn_eq_spanIn [Desingularization.LogResolution.FFiniteCharPos k] (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (H : DescentHypotheses τ z ξ π) (c : LogCoordinates ξ (π ξ)) (E : Set K)
    (hEz : E ⊆ nonUnitsIn z) (hEs : ∀ f ∈ E, IsUnitMultiple z τ f) (hEξ : ∀ a ∈ c.Q, a ≠ 0 → Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial c.e a ∈ spanIn ξ E) :
    ∃ (d' : ℕ) (W' : Fin d' → K), IsResiduePBasisLift z W' ∧ d' ≤ c.c + c.d ∧
      ∃ y' : Fin (c.c + c.d - d') → K, nonUnitsIn z = spanIn z (E ∪ Set.range y') := by
  classical
  obtain ⟨hloc, -, -, hnoeth, -, -, -⟩ := hB.pt H.pt
  have : IsLocalRing z := hB.loc_iff.mp hloc
  haveI := hnoeth
  obtain ⟨d', w, hres, hpb⟩ := exists_isResiduePBasisLift_isPBasis k hB z H.pt
  obtain ⟨hcz, -, hpr⟩ := charP_ringExpChar_and_prime (k := k) z Empty
  haveI : Fact (ringExpChar K).Prime := ⟨hpr⟩
  haveI := hcz
  let E' : Set z := {f | (f : K) ∈ E}
  have hmax : ∀ f : z, (f : K) ∈ nonUnitsIn z ↔ f ∈ maximalIdeal z := fun f => by
    rw [mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff]
    exact ⟨fun h => h.2, fun h => ⟨f.2, h⟩⟩
  have hE' : E' ⊆ maximalIdeal z := fun f hf => (hmax f).mp (hEz hf)
  obtain ⟨t, D, hadd, hleib, hkill, hind, y, hy⟩ := exists_independent_derivations_of_isPBasis (ringExpChar K) E' hE' w hpb
  have hbound := H.card_derivations_le_numFreeParams_add_numResidueLifts hB c E hEs hEz hEξ D (fun j => ⟨hadd j, hleib j⟩) (fun j f hf => hkill j f hf) hind
  let y' : Fin (c.c + c.d - d') → K := fun i => if h : (i : ℕ) < t then (y ⟨i, h⟩ : K) else 0
  refine ⟨d', fun i => (w i : K), hres, by omega, y', Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    have hxm : (⟨x, hx.1⟩ : z) ∈ Ideal.span (E' ∪ Set.range y) := by rw [hy]; exact (hmax _).mp hx
    change (⟨x, hx.1⟩ : z) ∈ Submodule.span z (E' ∪ Set.range y) at hxm
    suffices h : ∀ u ∈ Submodule.span z (E' ∪ Set.range y), (u : K) ∈ spanIn z (E ∪ Set.range y') from h _ hxm
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      rcases hu with hu | ⟨j, rfl⟩
      · exact subset_spanIn _ _ (Or.inl hu)
      · refine subset_spanIn _ _ (Or.inr ⟨⟨j, by omega⟩, ?_⟩)
        simp [y', j.2]
    | zero => exact zero_mem_spanIn _ _
    | add u v _ _ hu hv => exact add_mem_spanIn hu hv
    | smul r u _ hu => exact mul_mem_spanIn r.2 hu
  · have hsub : E ∪ Set.range y' ⊆ nonUnitsIn z := by
      rintro f (hf | ⟨i, rfl⟩)
      · exact hEz hf
      · simp only [y']
        split_ifs with h
        · refine (hmax _).mpr ?_
          rw [← hy]; exact Ideal.subset_span (Or.inr ⟨_, rfl⟩)
        · exact ⟨zero_mem z, fun h => h.2.1 rfl⟩
    calc spanIn z (E ∪ Set.range y') ⊆ spanIn z (nonUnitsIn z) := spanIn_mono hsub
      _ = nonUnitsIn z := hB.nonU_add hloc

theorem DescentHypotheses.exists_logCoordinates_numMonomials_eq_and_monoid_eq [Desingularization.LogResolution.FFiniteCharPos k] (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hA : PowerSeriesMapProperties k) (hK : PreservationProperties k) (hQ : MonomialsMemMono k)
    (H : DescentHypotheses τ z ξ π) (c : LogCoordinates ξ (π ξ)) :
    ∃ c' : LogCoordinates z (π z), ∃ h : c'.r = c.r, ∀ a, a ∈ c'.Q ↔ (fun i => a (Fin.cast h.symm i)) ∈ c.Q := by
  obtain ⟨e', he'⟩ := H.exists_units_laurentMonomial_mem_monomials hB hA hK hQ c
  set E : Set K := {f | ∃ a ∈ c.Q, a ≠ 0 ∧ f = ((∏ i, e' i ^ a i : Kˣ) : K)} with hE
  have hEz : E ⊆ nonUnitsIn z := by
    rintro f ⟨a, ha, ha0, rfl⟩; exact (he' a ha).2.2 ha0
  have hEs : ∀ f ∈ E, IsUnitMultiple z τ f := by
    rintro f ⟨a, ha, -, rfl⟩; exact H.isUnitMultiple_of_mem_monomials hK (he' a ha).1
  have hEξ : ∀ a ∈ c.Q, a ≠ 0 → Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial c.e a ∈ spanIn ξ E := by
    intro a ha ha0
    have h0 : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial e' a ≠ 0 := (he' a ha).1.2.1
    have : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial c.e a = Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial c.e a / Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial e' a * Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial e' a := by field_simp
    rw [this]; exact mul_mem_spanIn (he' a ha).2.1.1 (subset_spanIn _ _ ⟨a, ha, ha0, rfl⟩)
  obtain ⟨d', W', hres, hd, y', hmaxl⟩ := H.exists_isResiduePBasisLift_nonUnitsIn_eq_spanIn hB c E hEz hEs hEξ
  obtain ⟨a₀, ha₀, hord, hrad₀⟩ := c.bdry
  have hm₀ := (hQ K π ξ (H.isPoint_localization hB) (H.ideal_subset_localization hB) c a₀ ha₀).1
  have hb : radicalIn z (π z) = radicalIn z {Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial e' a₀} :=
    H.radicalIn_eq_radicalIn_singleton hB hK hm₀.1 (he' a₀ ha₀).1 (he' a₀ ha₀).2.1 hrad₀
  have hdim : c.r + (c.c + c.d - d') + d' = c.r + c.c + c.d := by omega
  refine ⟨(⟨c.r, c.c + c.d - d', d', e', c.Q, y', W', c.fg, c.sat, c.gen, hmaxl, hres, hdim ▸ c.dim,
    ⟨a₀, ha₀, hord, hb⟩⟩ : LogCoordinates z (π z)), rfl, fun a => Iff.rfl⟩

end
end GoodnessDescendsFromGenericTranslate

open Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate in
theorem goodnessDescendsFromGenericTranslate_of_preservationProperties (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hA : PowerSeriesMapProperties k) (hK : PreservationProperties k)
    (hQ : BirationalSubalgebras.LogCharts.MonomialsMemMono k) : GoodnessDescendsFromGenericTranslate k := by
  intro K _ _ σ _ τ z ξ π hmove hpt hkeep hgen hsub hne hext hrad
  have H : DescentHypotheses τ z ξ π := ⟨hmove, hpt, hkeep, hgen, hsub, hne, hext, hrad⟩
  exact ⟨fun m hm => H.exists_monomials_div_isUnitIn hB hA hK hm, fun m hm => H.mem_monomials_and_isUnitIn_iff hB hK hm, H.spanIn_monomials_nonUnitsIn_inter_eq hB hA hK,
    fun c => H.exists_logCoordinates_numMonomials_eq_and_monoid_eq hB hA hK hQ c⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
