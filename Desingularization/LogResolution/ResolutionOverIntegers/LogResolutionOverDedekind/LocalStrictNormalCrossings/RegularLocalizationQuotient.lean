import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.StrictNormalCrossingsStalk
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.QuasiExcellentResolution

section CotangentLinearIndependentGenerators

open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsLocusOpen

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus

theorem exists_span_eq_linearIndependent_cotangent {B : Type*} [CommRing B] [IsRegularLocalRing B] (I : Ideal B)
    (hIm : I ≤ maximalIdeal B) [IsRegularLocalRing (B ⧸ I)] :
    ∃ (c : ℕ) (F : Fin c → B) (h : ∀ j, F j ∈ maximalIdeal B), I = Ideal.span (Set.range F) ∧
      LinearIndependent (ResidueField B) (fun j => (maximalIdeal B).toCotangent ⟨F j, h j⟩) := by
  classical
  let κ := ResidueField B
  let T : Set (maximalIdeal B) := {x | (x : B) ∈ I}
  obtain ⟨b, hbS, hbspan, hbli⟩ :=
    exists_linearIndependent κ ((maximalIdeal B).toCotangent '' T)
  have : Finite b := hbli.finite
  let c := Nat.card b
  let eb : Fin c ≃ b := (Finite.equivFin b).symm
  have hx : ∀ j : Fin c, ∃ x : maximalIdeal B, (x : B) ∈ I ∧
      (maximalIdeal B).toCotangent x = (eb j : CotangentSpace B) := fun j => by
    obtain ⟨x, hx, h⟩ := hbS (eb j).2
    exact ⟨x, hx, h⟩
  choose x hxI hxc using hx
  let F : Fin c → B := fun j => (x j : B)
  have hF : ∀ j, F j ∈ maximalIdeal B := fun j => (x j).2
  have hcls : (fun j => (maximalIdeal B).toCotangent ⟨F j, hF j⟩) =
      Subtype.val ∘ eb := funext fun j => hxc j
  have hli : LinearIndependent κ (fun j => (maximalIdeal B).toCotangent ⟨F j, hF j⟩) := by
    rw [hcls]
    exact hbli.comp eb eb.injective
  have hJI : Ideal.span (Set.range F) ≤ I :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hxI j)
  obtain ⟨_, hregJ⟩ := Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.exists_isRegularLocalRing_quotient_span_of_linearIndependent F hF hli
  have hK : Submodule.span κ (Set.range fun j => (maximalIdeal B).toCotangent ⟨F j, hF j⟩) =
      Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularQuotientCotangent.cotangentImage I := by
    rw [hcls, eb.surjective.range_comp, Subtype.range_coe, hbspan]
    rfl
  have hup := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularQuotientCotangent.spanFinrank_maximalIdeal_quotient_le_finrank (Ideal.span (Set.range F)) F hF
    (fun j => Ideal.subset_span ⟨j, rfl⟩)
  rw [hK] at hup
  have hlow := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularQuotientCotangent.finrank_quot_cotangentImage_le_spanFinrank I hIm
  have hdimJ : ringKrullDim (B ⧸ Ideal.span (Set.range F)) ≤
      ((maximalIdeal (B ⧸ I)).spanFinrank : WithBot ℕ∞) :=
    (ringKrullDim_le_spanFinrank_maximalIdeal _).trans (by exact_mod_cast hup.trans hlow)
  have hdimI : ringKrullDim (B ⧸ I) = ((maximalIdeal (B ⧸ I)).spanFinrank : WithBot ℕ∞) :=
    IsRegularLocalRing.spanFinrank_maximalIdeal.symm
  refine ⟨c, F, hF, le_antisymm ?_ hJI, hli⟩
  intro z hz
  by_contra hzJ
  have := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain (B ⧸ Ideal.span (Set.range F))
  let zb := Ideal.Quotient.mk (Ideal.span (Set.range F)) z
  have hz0 : zb ≠ 0 := fun h => hzJ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hdrop := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hz0)
  let f1 : B ⧸ Ideal.span (Set.range F) →+* B ⧸ I := Ideal.Quotient.factor hJI
  have hf1z : ∀ a ∈ Ideal.span {zb}, f1 a = 0 := by
    intro a ha
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul]
    have : f1 zb = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
    rw [this, mul_zero]
  let f2 := Ideal.Quotient.lift (Ideal.span {zb}) f1 hf1z
  have hf2 : Function.Surjective f2 := by
    intro w
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective w
    exact ⟨Ideal.Quotient.mk _ (Ideal.Quotient.mk _ a), rfl⟩
  have hle := ringKrullDim_le_of_surjective f2 hf2
  have h := (add_le_add hle (le_refl (1 : WithBot ℕ∞))).trans (hdrop.trans hdimJ)
  rw [hdimI] at h
  have h' : (maximalIdeal (B ⧸ I)).spanFinrank + 1 ≤ (maximalIdeal (B ⧸ I)).spanFinrank := by
    exact_mod_cast h
  omega

theorem mem_maximalIdeal_mul_of_mem_sq {B : Type*} [CommRing B] [IsRegularLocalRing B] (I : Ideal B)
    (hIm : I ≤ maximalIdeal B) [IsRegularLocalRing (B ⧸ I)] {x : B} (hxI : x ∈ I)
    (hx2 : x ∈ maximalIdeal B ^ 2) : x ∈ maximalIdeal B * I := by
  obtain ⟨c, F, hF, rfl, hli⟩ := exists_span_eq_linearIndependent_cotangent I hIm
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hxI
  have hind := (linearIndependent_toCotangent_iff F hF).mp hli
  simp only [smul_eq_mul] at hx2 ⊢
  have hr := hind.2 r hx2
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (hr i) (Ideal.subset_span ⟨i, rfl⟩)

theorem mem_span_of_sum_mul_eq_zero {B : Type*} [CommRing B] [IsRegularLocalRing B] {k : ℕ} (g : Fin k → B)
    (hg : LinearIndependentCotangent g) (a : Fin k → B) (ha : ∑ i, a i * g i = 0) (i : Fin k) :
    a i ∈ Ideal.span (Set.range g) := by
  classical
  set s : Set (Fin k) := {j | j ≠ i}
  let r' : s → B := fun j => g j
  have hr' : ∀ j, r' j ∈ maximalIdeal B := fun j => hg.1 j
  have hli := (linearIndependent_toCotangent_iff g hg.1).mpr hg
  have hli' : LinearIndependent (ResidueField B)
      (fun j => (maximalIdeal B).toCotangent ⟨r' j, hr' j⟩) :=
    hli.comp (fun j : s => (j : Fin k)) Subtype.val_injective
  obtain ⟨_, hJreg⟩ := Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.exists_isRegularLocalRing_quotient_span_of_linearIndependent r' hr' hli'
  set J := Ideal.span (Set.range r')
  have hJ : J = Ideal.span (g '' s) := by rw [Set.image_eq_range]
  have := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain (B ⧸ J)
  have hJle : J ≤ Ideal.span (Set.range g) := by
    rw [hJ]
    exact Ideal.span_mono (Set.image_subset_range _ _)
  have hsum := Finset.add_sum_erase Finset.univ (fun j => a j * g j) (Finset.mem_univ i)
  rw [ha] at hsum
  have hmem : a i * g i ∈ J := by
    have h1 : a i * g i = -∑ j ∈ Finset.univ.erase i, a j * g j := eq_neg_of_add_eq_zero_left hsum
    rw [h1]
    refine J.neg_mem (Ideal.sum_mem _ fun j hj => Ideal.mul_mem_left _ _ ?_)
    rw [hJ]
    exact Ideal.subset_span ⟨j, Finset.ne_of_mem_erase hj, rfl⟩
  have hgi : g i ∉ J := by
    intro h
    rw [hJ] at h
    obtain ⟨l, hl, hlx⟩ := (Finsupp.mem_span_image_iff_linearCombination B).mp h
    have hsumf : ∀ c : Fin k →₀ B, ∑ j, c j * g j = Finsupp.linearCombination B g c := by
      intro c
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype] <;> simp [smul_eq_mul]
    have hli0 : l i = 0 := (Finsupp.mem_supported' B l).mp hl i (by simp [s])
    have hz : ∑ j, ((Finsupp.single i (1 : B) - l : Fin k →₀ B) j) * g j = 0 := by
      rw [hsumf, map_sub, hlx, Finsupp.linearCombination_single, one_smul, sub_self]
    have h2 := hg.2 _ (by rw [hz]; exact zero_mem _) i
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same, hli0, sub_zero] at h2
    exact (maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).mpr h2)
  have hq : Ideal.Quotient.mk J (a i) * Ideal.Quotient.mk J (g i) = 0 := by
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rcases mul_eq_zero.mp hq with h | h
  · exact hJle (Ideal.Quotient.eq_zero_iff_mem.mp h)
  · exact absurd (Ideal.Quotient.eq_zero_iff_mem.mp h) hgi

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsLocusOpen

end CotangentLinearIndependentGenerators

section RegularLocalizationQuotient

open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsLocusOpen

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus

theorem isRegularLocalRing_localization_quotient_iff {A : Type*} [CommRing A] (I : Ideal A) (q : Ideal (A ⧸ I)) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) ↔
      IsRegularLocalRing (Localization.AtPrime (q.comap (Ideal.Quotient.mk I)) ⧸
        I.map (algebraMap A (Localization.AtPrime (q.comap (Ideal.Quotient.mk I))))) := by
  set f := Ideal.Quotient.mk I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker (Localization.localRingHom (q.comap f) q f rfl) =
      (RingHom.ker f).map (algebraMap A (Localization.AtPrime (q.comap f))) :=
    IsLocalization.ker_map (M := (q.comap f).primeCompl)
      (S := Localization.AtPrime (q.comap f)) (Localization.AtPrime q) f
      (Submonoid.map_comap_eq_of_surjective (f := f) hf q.primeCompl)
  rw [Ideal.mk_ker] at hker
  let e := (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective (localRingHom_surjective f hf q))
  constructor
  · intro h; exact IsRegularLocalRing.of_ringEquiv e.symm
  · intro h; exact IsRegularLocalRing.of_ringEquiv e

theorem isRegularLocalRing_localization_quotient_iff_of_comap_eq {A : Type*} [CommRing A] (I : Ideal A) (P : Ideal A) [P.IsPrime]
    (q : Ideal (A ⧸ I)) [q.IsPrime] (hq : q.comap (Ideal.Quotient.mk I) = P) :
    IsRegularLocalRing (Localization.AtPrime q) ↔
      IsRegularLocalRing (Localization.AtPrime P ⧸ I.map (algebraMap A (Localization.AtPrime P))) := by
  subst hq; exact isRegularLocalRing_localization_quotient_iff I q

theorem isPrime_map_mk_and_comap_map_eq {A : Type*} [CommRing A] (I P : Ideal A) [P.IsPrime] (hIP : I ≤ P) :
    (P.map (Ideal.Quotient.mk I)).IsPrime ∧ (P.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = P := by
  refine ⟨Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hIP), ?_⟩
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
    sup_eq_left.mpr hIP]

theorem exists_nhd_isRegularLocalRing_linearIndependentCotangent (R : Type u) [CommRing R] [IsNoetherianRing R] (hJ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HasOpenRegularLocusOfFiniteType R)
    (A : Type u) [CommRing A] [Algebra R A] [Algebra.FiniteType R A] (p : Ideal A) [p.IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime p)) {k : ℕ} (g : Fin k → A)
    (hg : LinearIndependentCotangent (fun i => algebraMap A (Localization.AtPrime p) (g i))) :
    ∃ s ∉ p, ∀ (p' : Ideal A) [p'.IsPrime], s ∉ p' → (∀ i, g i ∈ p') →
      IsRegularLocalRing (Localization.AtPrime p') ∧
        LinearIndependentCotangent (fun i => algebraMap A (Localization.AtPrime p') (g i)) := by
  classical
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  haveI := hreg
  set I : Ideal A := Ideal.span (Set.range g) with hIdef
  have hgp : ∀ i, g i ∈ p := fun i =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p _).mp (hg.1 i)
  have hIp : I ≤ p := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hgp i)
  have hImap : ∀ (P : Ideal A) [P.IsPrime], I.map (algebraMap A (Localization.AtPrime P)) =
      Ideal.span (Set.range fun i => algebraMap A (Localization.AtPrime P) (g i)) := by
    intro P _; rw [hIdef, Ideal.map_span, ← Set.range_comp]; rfl
  obtain ⟨_, ⟨s1, rfl⟩, hp1, hsub1⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show (⟨p, inferInstance⟩ : PrimeSpectrum A) ∈
        {Q : PrimeSpectrum A | IsRegularLocalRing (Localization.AtPrime Q.asIdeal)} from hreg) (hJ A)
  have hs1 : s1 ∉ p := hp1
  haveI : Algebra.FiniteType R (A ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ_surjective R I)
  obtain ⟨hq0, hq0c⟩ := isPrime_map_mk_and_comap_map_eq I p hIp
  have hregq0 : IsRegularLocalRing (Localization.AtPrime (p.map (Ideal.Quotient.mk I))) := by
    rw [isRegularLocalRing_localization_quotient_iff_of_comap_eq I p _ hq0c, hImap p]
    have hli := (linearIndependent_toCotangent_iff _ hg.1).mpr hg
    obtain ⟨_, h⟩ := Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.exists_isRegularLocalRing_quotient_span_of_linearIndependent _ hg.1 hli
    exact h
  obtain ⟨_, ⟨t', rfl⟩, hp2, hsub2⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show (⟨p.map (Ideal.Quotient.mk I), hq0⟩ : PrimeSpectrum (A ⧸ I)) ∈
        {Q : PrimeSpectrum (A ⧸ I) | IsRegularLocalRing (Localization.AtPrime Q.asIdeal)} from hregq0)
      (hJ (A ⧸ I))
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t'
  have ht : t ∉ p := fun h => hp2 (Ideal.mem_map_of_mem _ h)
  set C : Ideal A := Ideal.span {x | ∃ a : Fin k → A, ∑ i, a i * g i = 0 ∧ ∃ i, a i = x}
  have hCle : C.map (algebraMap A (Localization.AtPrime p)) ≤
      (Ideal.span (Set.range g)).map (algebraMap A (Localization.AtPrime p)) := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨a, ha, i, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, ← hIdef, hImap p]
    refine mem_span_of_sum_mul_eq_zero _ hg (fun i => algebraMap A _ (a i)) ?_ i
    simp only [← map_mul, ← map_sum, ha, map_zero]
  obtain ⟨s0, hs0p, hs0⟩ := exists_notMem_forall_mul_mem_span_of_map_le C g p hCle
  refine ⟨s0 * s1 * t, ?_, ?_⟩
  · intro h
    rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
    · rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
      exacts [hs0p h, hs1 h]
    · exact ht h
  intro p' _ hs hgp'
  have hs0' : s0 ∉ p' := fun h => hs (p'.mul_mem_right _ (p'.mul_mem_right _ h))
  have hs1' : s1 ∉ p' := fun h => hs (p'.mul_mem_right _ (p'.mul_mem_left _ h))
  have ht' : t ∉ p' := fun h => hs (p'.mul_mem_left _ h)
  have hIp' : I ≤ p' := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hgp' i)
  have hreg' : IsRegularLocalRing (Localization.AtPrime p') :=
    hsub1 (show (⟨p', inferInstance⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen s1 from hs1')
  haveI := hreg'
  obtain ⟨hq', hq'c⟩ := isPrime_map_mk_and_comap_map_eq I p' hIp'
  have hregq' : IsRegularLocalRing (Localization.AtPrime (p'.map (Ideal.Quotient.mk I))) :=
    hsub2 (show (⟨p'.map (Ideal.Quotient.mk I), hq'⟩ : PrimeSpectrum (A ⧸ I)) ∈
      PrimeSpectrum.basicOpen (Ideal.Quotient.mk I t) from fun h => ht' (by
        have := Ideal.mem_comap.mpr h; rwa [hq'c] at this))
  have hquot' := (isRegularLocalRing_localization_quotient_iff_of_comap_eq I p' _ hq'c).mp hregq'
  rw [hImap p'] at hquot'
  set g' := fun i => algebraMap A (Localization.AtPrime p') (g i) with hg'def
  have hg'm : ∀ i, g' i ∈ maximalIdeal (Localization.AtPrime p') := fun i =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p' _).mpr (hgp' i)
  refine ⟨hreg', hg'm, fun r hr i => ?_⟩
  haveI := hquot'
  have hIm' : Ideal.span (Set.range g') ≤ maximalIdeal (Localization.AtPrime p') :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hg'm j)
  have hx := mem_maximalIdeal_mul_of_mem_sq _ hIm'
    (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)) hr
  obtain ⟨b, hb, hbx⟩ : ∃ b : Fin k → Localization.AtPrime p', (∀ j, b j ∈ maximalIdeal _) ∧
      ∑ j, b j * g' j = ∑ j, r j * g' j := by
    have hx' : ∑ j, r j * g' j ∈ maximalIdeal (Localization.AtPrime p') • Ideal.span (Set.range g') := by
      rw [Ideal.smul_eq_mul]; exact hx
    obtain ⟨a, ha, hax⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ _ _).mp hx'
    refine ⟨a, ha, ?_⟩
    rw [← hax, Finsupp.sum_fintype _ _ (by simp)]
    simp only [smul_eq_mul]
  set c : Fin k → Localization.AtPrime p' := fun j => r j - b j with hcdef
  have hc : ∑ j, c j * g' j = 0 := by
    simp only [hcdef, sub_mul, Finset.sum_sub_distrib, hbx, sub_self]
  obtain ⟨u, hu⟩ := IsLocalization.exist_integer_multiples p'.primeCompl Finset.univ c
  choose a' ha' using fun j => RingHom.mem_rangeS.mp (hu j (Finset.mem_univ j))
  have h0 : algebraMap A (Localization.AtPrime p') (∑ j, a' j * g j) = 0 := by
    simp only [map_sum, map_mul, ha', Algebra.smul_def, mul_assoc, ← Finset.mul_sum]
    rw [show (∑ j, c j * algebraMap A (Localization.AtPrime p') (g j)) = 0 from hc, mul_zero]
  obtain ⟨w, hw⟩ := (IsLocalization.map_eq_zero_iff p'.primeCompl _ _).mp h0
  have hrel : ∑ j, ((w : A) * a' j) * g j = 0 := by
    simp only [mul_assoc, ← Finset.mul_sum]; exact hw
  have hC : (w : A) * a' i ∈ C := Ideal.subset_span ⟨_, hrel, i, rfl⟩
  have h1 : s0 * ((w : A) * a' i) ∈ p' := hIp' (hs0 _ hC)
  have ha'i : a' i ∈ p' := by
    rcases Ideal.IsPrime.mem_or_mem ‹_› h1 with h | h
    · exact absurd h hs0'
    · rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
      · exact absurd h w.2
      · exact h
  have hci : c i ∈ maximalIdeal (Localization.AtPrime p') := by
    have h2 : algebraMap A (Localization.AtPrime p') (a' i) ∈ maximalIdeal _ :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p' _).mpr ha'i
    rw [ha' i, Algebra.smul_def] at h2
    have hu' : IsUnit (algebraMap A (Localization.AtPrime p') u) := IsLocalization.map_units _ u
    exact (Ideal.unit_mul_mem_iff_mem _ hu').mp h2
  have hri : r i = c i + b i := by simp [hcdef]
  rw [hri]; exact Ideal.add_mem _ hci (hb i)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsLocusOpen

end RegularLocalizationQuotient
