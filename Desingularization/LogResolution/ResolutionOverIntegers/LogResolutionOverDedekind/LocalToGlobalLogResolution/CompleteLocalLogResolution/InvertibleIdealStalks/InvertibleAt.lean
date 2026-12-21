import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SchemeLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.OrderPullback

section SncAtIsoStalkMap

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

namespace InvertibleIdealPullback

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

theorem stalkIdeal_eq_hironakaStalkIdeal {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    stalkIdeal I x = Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal I x := by
  unfold stalkIdeal Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal
  exact iSup_subtype'

theorem stalkIdeal_comap {X Y : Scheme.{u}} (h : Y ⟶ X) (I : X.IdealSheafData) (y : Y) :
    stalkIdeal (I.comap h) y = Ideal.map (h.stalkMap y).hom (stalkIdeal I (h.base y)) := by
  rw [stalkIdeal_eq_hironakaStalkIdeal, stalkIdeal_eq_hironakaStalkIdeal, Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_comap]

theorem stalkIdeal_eq_map_germ {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) (U : X.affineOpens)
    (hx : x ∈ U.1) : stalkIdeal I x = Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U) := by
  rw [stalkIdeal_eq_hironakaStalkIdeal, Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_eq_map_germ]

theorem map_mem_nonZeroDivisors {O O' : Type u} [CommRing O] [CommRing O'] (e : O ≃+* O') {f : O}
    (hf : f ∈ nonZeroDivisors O) : e f ∈ nonZeroDivisors O' := by
  rw [mem_nonZeroDivisors_iff_right] at hf ⊢
  intro y hy
  have h1 : e.symm y * f = 0 := by
    apply e.injective
    rw [map_mul, RingEquiv.apply_symm_apply, hy, map_zero]
  have h2 := hf _ h1
  simpa using congrArg e h2

theorem map_symm_map {O O' : Type u} [CommRing O] [CommRing O'] (e : O ≃+* O') (I : Ideal O) :
    (I.map e).map e.symm = I :=
  Ideal.map_of_equiv e

theorem isInvertibleIdeal_map {O O' : Type u} [CommRing O] [CommRing O'] (e : O ≃+* O') (I : Ideal O)
    (h : IsInvertibleIdeal O I) : IsInvertibleIdeal O' (I.map e) := by
  obtain ⟨f, hf, rfl⟩ := h
  exact ⟨e f, map_mem_nonZeroDivisors e hf, by rw [Ideal.map_span, Set.image_singleton]⟩

theorem isInvertibleIdeal_map_iff {O O' : Type u} [CommRing O] [CommRing O'] (e : O ≃+* O') (I : Ideal O) :
    IsInvertibleIdeal O' (I.map e) ↔ IsInvertibleIdeal O I := by
  refine ⟨fun h => ?_, isInvertibleIdeal_map e I⟩
  have := isInvertibleIdeal_map e.symm _ h
  rwa [map_symm_map] at this

theorem isSncIdealFamily_map {O O' : Type u} [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O']
    (e : O ≃+* O') (P : Ideal O) {ι : Type} (H : ι → Ideal O) (h : IsSncIdealFamily O P H) :
    IsSncIdealFamily O' (P.map e) (fun j => (H j).map e) := by
  obtain ⟨hreg, n, z, b, a, hz, hP, hH, h1, h2, h3⟩ := h
  have := hreg
  refine ⟨IsRegularLocalRing.of_ringEquiv e, n, fun k => e (z k), b, a, ⟨?_, ?_⟩, ?_, ?_, h1, h2, h3⟩
  · rw [show (Set.range fun k => e (z k)) = e '' Set.range z from Set.range_comp e z, ← Ideal.map_span, hz.1,
      map_ringEquiv_maximalIdeal]
  · rw [← ringKrullDim_eq_of_ringEquiv e]
    exact hz.2
  · rw [hP, Ideal.map_span, Set.image_singleton, map_prod]
    simp only [map_pow]
  · intro j
    show Ideal.map e (H j) = _
    rw [hH j, Ideal.map_span, Set.image_singleton, map_prod]
    simp only [map_pow]

theorem isSncIdealFamily_map_iff {O O' : Type u} [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O']
    (e : O ≃+* O') (P : Ideal O) {ι : Type} (H : ι → Ideal O) :
    IsSncIdealFamily O' (P.map e) (fun j => (H j).map e) ↔ IsSncIdealFamily O P H := by
  refine ⟨fun h => ?_, isSncIdealFamily_map e P H⟩
  have := isSncIdealFamily_map e.symm _ _ h
  simpa only [map_symm_map] using this

end InvertibleIdealPullback

theorem isSncAt_iff_of_isIso_stalkMap : IsSncAtIffOfIsIsoStalkMap.{u} := by
  intro W Y ρ w hiso
  let e := (asIso (ρ.stalkMap w)).commRingCatIsoToRingEquiv
  have he : ∀ I : Ideal (Y.presheaf.stalk (ρ.base w)), Ideal.map (ρ.stalkMap w).hom I = I.map e :=
    fun I => rfl
  refine ⟨fun E ι dd => ?_, fun a => ?_⟩
  · unfold IsSncAt comapFamily
    simp only [InvertibleIdealPullback.stalkIdeal_comap, he]
    exact InvertibleIdealPullback.isSncIdealFamily_map_iff e _ _
  · unfold IsInvertibleAt
    rw [InvertibleIdealPullback.stalkIdeal_comap, he]
    exact InvertibleIdealPullback.isInvertibleIdeal_map_iff e _

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

end SncAtIsoStalkMap

section InvertibleAtComap

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.InvertibleIdealPullback

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

theorem exists_mem_mul_mem_of_map_le {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) (hM : IsLocalization M S) (A B : Ideal R)
    (hA : Submodule.FG A)
    (hAB : Ideal.map (algebraMap R S) A ≤ Ideal.map (algebraMap R S) B) :
    ∃ u : R, u ∈ M ∧ ∀ a ∈ A, u * a ∈ B := by
  classical
  have := hM
  obtain ⟨G, hG⟩ := hA
  have key : ∀ a : R, ∃ u : R, u ∈ M ∧ (a ∈ A → u * a ∈ B) := by
    intro a
    by_cases ha : a ∈ A
    · have h1 : algebraMap R S a ∈ Ideal.map (algebraMap R S) B :=
        hAB (Ideal.mem_map_of_mem _ ha)
      rw [IsLocalization.mem_map_algebraMap_iff (M := M) (S := S)] at h1
      obtain ⟨⟨b, s⟩, hEq⟩ := h1
      rw [← map_mul] at hEq
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (M := M) (S := S)).mp hEq
      refine ⟨(c : R) * (s : R), M.mul_mem c.2 s.2, fun _ => ?_⟩
      have hcalc : (c : R) * (s : R) * a = (c : R) * (b : R) := by linear_combination hc
      rw [hcalc]
      exact Ideal.mul_mem_left B _ b.2
    · exact ⟨1, M.one_mem, fun hmem => absurd hmem ha⟩
  choose u huM huB using key
  refine ⟨∏ g ∈ G, u g, (Submonoid.prod_mem M fun g _ => huM g), ?_⟩
  intro a ha
  rw [← hG] at ha
  induction ha using Submodule.span_induction with
  | mem z hz =>
      have hzG : z ∈ G := Finset.mem_coe.mp hz
      have hzA : z ∈ A := by rw [← hG]; exact Submodule.subset_span hz
      rw [← Finset.mul_prod_erase G u hzG]
      have hre : u z * (∏ g ∈ G.erase z, u g) * z
          = (∏ g ∈ G.erase z, u g) * (u z * z) := by ring
      rw [hre]
      exact Ideal.mul_mem_left B _ (huB z hzA)
  | zero => rw [mul_zero]; exact B.zero_mem
  | add y z _ _ hy hz => rw [mul_add]; exact B.add_mem hy hz
  | smul c y _ hy =>
      rw [smul_eq_mul, mul_left_comm]
      exact Ideal.mul_mem_left B c hy

theorem isInvertibleAt_of_eq_span_nonZeroDivisor {X : Scheme.{u}} (a : X.IdealSheafData) (U : X.affineOpens) (f : Γ(X, U.1))
    (hf : f ∈ nonZeroDivisors Γ(X, U.1)) (hU : a.ideal U = Ideal.span {f}) (x : X) (hx : x ∈ U.1) :
    IsInvertibleAt a x := by
  refine ⟨(X.presheaf.germ U.1 x hx).hom f, ?_, ?_⟩
  · letI : Algebra Γ(X, U.1) (X.presheaf.stalk x) := (X.presheaf.germ U.1 x hx).hom.toAlgebra
    haveI := U.2.isLocalization_stalk ⟨x, hx⟩
    exact IsLocalization.nonZeroDivisors_le_comap (U.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) hf
  · rw [stalkIdeal_eq_map_germ a x U hx, hU, Ideal.map_span, Set.image_singleton]

theorem exists_affine_span_nonZeroDivisor_of_isInvertibleAt {X : Scheme.{u}} [IsLocallyNoetherian X] (a : X.IdealSheafData) (x : X)
    (h : IsInvertibleAt a x) : ∃ (U : X.affineOpens) (f : Γ(X, U.1)), x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧
      a.ideal U = Ideal.span {f} := by
  obtain ⟨U, hU, hxU, -⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  have hU' : U ∈ X.affineOpens := hU
  haveI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU'⟩
  letI : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
  have hloc : IsLocalization (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl (X.presheaf.stalk x) :=
    hU.isLocalization_stalk ⟨x, hxU⟩
  set M := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl with hMdef
  set I := a.ideal ⟨U, hU'⟩ with hIdef
  obtain ⟨f0, hf0, hI⟩ := h
  have hIx : Ideal.map (algebraMap Γ(X, U) (X.presheaf.stalk x)) I = Ideal.span {f0} := by
    rw [← hI]; exact (stalkIdeal_eq_map_germ a x ⟨U, hU'⟩ hxU).symm
  have hf0m : f0 ∈ Ideal.map (algebraMap Γ(X, U) (X.presheaf.stalk x)) I :=
    hIx ▸ Ideal.mem_span_singleton_self f0
  rw [IsLocalization.mem_map_algebraMap_iff M] at hf0m
  obtain ⟨⟨⟨g, hgI⟩, s⟩, hgs⟩ := hf0m
  simp only at hgs
  have hsu : IsUnit (algebraMap Γ(X, U) (X.presheaf.stalk x) (s : Γ(X, U))) :=
    IsLocalization.map_units _ s
  have hgx : Ideal.map (algebraMap Γ(X, U) (X.presheaf.stalk x)) I =
      Ideal.span {algebraMap Γ(X, U) (X.presheaf.stalk x) g} := by
    rw [hIx, ← hgs, Ideal.span_singleton_mul_right_unit hsu]
  have hgnz : algebraMap Γ(X, U) (X.presheaf.stalk x) g ∈ nonZeroDivisors (X.presheaf.stalk x) := by
    rw [← hgs]; exact mul_mem hf0 hsu.mem_nonZeroDivisors
  obtain ⟨t, htM, ht⟩ := exists_mem_mul_mem_of_map_le M hloc I (Ideal.span {g})
    (IsNoetherian.noetherian _) (le_of_eq (by rw [hgx, Ideal.map_span, Set.image_singleton]))
  let A : Ideal Γ(X, U) := LinearMap.ker (LinearMap.mulLeft Γ(X, U) g)
  have hA : ∀ y, y ∈ A ↔ g * y = 0 := fun y => by simp [A]
  obtain ⟨t', ht'M, ht'⟩ := exists_mem_mul_mem_of_map_le M hloc A ⊥ (IsNoetherian.noetherian _) (by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    rw [Ideal.mem_comap, Ideal.map_bot, Ideal.mem_bot]
    have h0 : algebraMap Γ(X, U) (X.presheaf.stalk x) g * algebraMap Γ(X, U) (X.presheaf.stalk x) y = 0 := by
      rw [← map_mul, (hA y).1 hy, map_zero]
    exact (mem_nonZeroDivisors_iff_left.1 hgnz) _ h0)
  set r := t * t' with hr
  have hrM : r ∈ M := M.mul_mem htM ht'M
  have hxr : x ∈ X.basicOpen r := by
    rw [X.mem_basicOpen r x hxU]
    exact IsLocalization.map_units (X.presheaf.stalk x) (⟨r, hrM⟩ : M)
  haveI hlocr := hU.isLocalization_basicOpen r
  refine ⟨X.affineBasicOpen (U := ⟨U, hU'⟩) r, algebraMap Γ(X, U) Γ(X, X.basicOpen r) g, hxr, ?_, ?_⟩
  · show algebraMap Γ(X, U) Γ(X, X.basicOpen r) g ∈ nonZeroDivisors Γ(X, X.basicOpen r)
    rw [mem_nonZeroDivisors_iff_right]
    intro y hy
    obtain ⟨⟨c, d⟩, hcd⟩ := IsLocalization.surj (Submonoid.powers r) y
    simp only at hcd
    have h1 : algebraMap Γ(X, U) Γ(X, X.basicOpen r) (c * g) = 0 := by
      rw [map_mul, ← hcd, mul_right_comm, hy, zero_mul]
    obtain ⟨m, hm⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers r) Γ(X, X.basicOpen r) (c * g)).1 h1
    have h2 : (m : Γ(X, U)) * c ∈ A := (hA _).2 (by linear_combination hm)
    have h3 : t' * ((m : Γ(X, U)) * c) = 0 := by simpa using ht' _ h2
    have h4 : algebraMap Γ(X, U) Γ(X, X.basicOpen r) c = 0 := by
      rw [IsLocalization.map_eq_zero_iff (Submonoid.powers r)]
      refine ⟨⟨r * m, (Submonoid.powers r).mul_mem (Submonoid.mem_powers r) m.2⟩, ?_⟩
      show r * (m : Γ(X, U)) * c = 0
      have key : ∀ z : Γ(X, U), r * z * c = t * (t' * (z * c)) := fun z => by rw [hr]; ring
      rw [key, h3, mul_zero]
    rw [h4] at hcd
    exact (IsLocalization.map_units Γ(X, X.basicOpen r) d).mul_left_eq_zero.1 hcd
  · have e1 := a.map_ideal_basicOpen ⟨U, hU'⟩ r
    change Ideal.map (algebraMap Γ(X, U) Γ(X, X.basicOpen r)) I = _ at e1
    rw [← e1]
    show Ideal.map (algebraMap Γ(X, U) Γ(X, X.basicOpen r)) I =
      (Ideal.span {algebraMap Γ(X, U) Γ(X, X.basicOpen r) g} : Ideal Γ(X, X.basicOpen r))
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro i hi
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (ht i hi)
      rw [Ideal.mem_comap, Ideal.mem_span_singleton']
      have hru : IsUnit (algebraMap Γ(X, U) Γ(X, X.basicOpen r) r) :=
        IsLocalization.map_units Γ(X, X.basicOpen r) (⟨r, Submonoid.mem_powers r⟩ : Submonoid.powers r)
      have htu : IsUnit (algebraMap Γ(X, U) Γ(X, X.basicOpen r) t) := by
        rw [hr, map_mul] at hru; exact isUnit_of_mul_isUnit_left hru
      obtain ⟨v, hv⟩ := htu
      refine ⟨↑v⁻¹ * algebraMap Γ(X, U) Γ(X, X.basicOpen r) c, ?_⟩
      rw [mul_assoc, ← map_mul, hc, map_mul, ← hv, ← mul_assoc, Units.inv_mul, one_mul]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ hgI

theorem isInvertibleAt_comap_iff {V Y : Scheme.{u}} (j : V ⟶ Y) [IsOpenImmersion j] (a : Y.IdealSheafData) (v : V) :
    IsInvertibleAt (a.comap j) v ↔ IsInvertibleAt a (j.base v) :=
  (isSncAt_iff_of_isIso_stalkMap V Y j v inferInstance).2 a

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.InvertibleIdealPullback

end InvertibleAtComap

section InvertibleAt

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

theorem isInvertibleAt_iff_isEffectiveCartier : IsInvertibleAtIffIsEffectiveCartier.{u} := by
  intro Y _ a
  constructor
  · intro h x
    exact InvertibleIdealPullback.exists_affine_span_nonZeroDivisor_of_isInvertibleAt a x (h x)
  · intro h y
    obtain ⟨U, f, hx, hf, hU⟩ := h y
    exact InvertibleIdealPullback.isInvertibleAt_of_eq_span_nonZeroDivisor a U f hf hU y hx

theorem isInvertibleAt_nhds : IsInvertibleAtNhds.{u} := by
  intro Y _ a y h
  obtain ⟨U, f, hy, hf, hU⟩ := InvertibleIdealPullback.exists_affine_span_nonZeroDivisor_of_isInvertibleAt a y h
  exact ⟨U.1, hy, fun y' hy' => InvertibleIdealPullback.isInvertibleAt_of_eq_span_nonZeroDivisor a U f hf hU y' hy'⟩

namespace InvertibleIdealPullback

theorem isLocallyGeneratedByNonZeroDivisor_comap_of_isInvertibleAt {V Y : Scheme.{u}} [IsLocallyNoetherian V] (j : V ⟶ Y) [IsOpenImmersion j]
    (a : Y.IdealSheafData) (h : ∀ v : V, IsInvertibleAt a (j.base v)) : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (a.comap j) :=
  (isInvertibleAt_iff_isEffectiveCartier V (a.comap j)).1 fun v => (isInvertibleAt_comap_iff j a v).2 (h v)

theorem isInvertibleAt_of_isLocallyGeneratedByNonZeroDivisor_comap {V Y : Scheme.{u}} (j : V ⟶ Y) [IsOpenImmersion j] (a : Y.IdealSheafData)
    (h : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (a.comap j)) (v : V) : IsInvertibleAt a (j.base v) := by
  obtain ⟨U, f, hx, hf, hU⟩ := h v
  exact (isInvertibleAt_comap_iff j a v).1 (isInvertibleAt_of_eq_span_nonZeroDivisor _ U f hf hU v hx)

theorem exists_isOpenImmersion_section_of_isIso {Y W : Scheme.{u}} (ρ : W ⟶ Y) (V : Y.Opens) [IsIso (ρ ∣_ V)] :
    ∃ g : V.toScheme ⟶ W, IsOpenImmersion g ∧ g ≫ ρ = V.ι :=
  ⟨inv (ρ ∣_ V) ≫ (ρ ⁻¹ᵁ V).ι, inferInstance, by
    rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]⟩

end InvertibleIdealPullback

theorem isIso_restrict_of_isInvertibleAt : IsIsoRestrictOfIsInvertibleAt.{u} := by
  intro Y W _ ρ a hb V hV
  exact (hb.restrict V).isIso_of_isLocallyGeneratedByNonZeroDivisor (InvertibleIdealPullback.isLocallyGeneratedByNonZeroDivisor_comap_of_isInvertibleAt V.ι a fun v => hV _ v.2)

theorem isInvertibleAt_of_isIso_restrict : IsInvertibleAtOfIsIsoRestrict.{u} := by
  intro Y W ρ a hb V hV y hy
  haveI := hV
  obtain ⟨g, hg, hgρ⟩ := InvertibleIdealPullback.exists_isOpenImmersion_section_of_isIso ρ V
  haveI := hg
  have hec : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (a.comap V.ι) := by
    rw [← hgρ, Scheme.IdealSheafData.comap_comp]
    exact hb.1.comap_of_isOpenImmersion g
  simpa using InvertibleIdealPullback.isInvertibleAt_of_isLocallyGeneratedByNonZeroDivisor_comap V.ι a hec ⟨y, hy⟩

theorem isInvertibleAt_blowup_comp : IsInvertibleAtBlowupComp.{u} := by
  intro Y W W' _ ρ ρ' a K a' hb hb' hbK y hy hy'
  obtain ⟨V, hyV, hV⟩ := isInvertibleAt_nhds Y a y hy
  haveI := isIso_restrict_of_isInvertibleAt Y W ρ a hb V hV
  obtain ⟨g, hg, hgρ⟩ := InvertibleIdealPullback.exists_isOpenImmersion_section_of_isIso ρ V
  haveI := hg
  have hρg : ρ.base (g.base ⟨y, hyV⟩) = y := by
    exact congrArg (fun φ : V.toScheme ⟶ Y => φ.base ⟨y, hyV⟩) hgρ
  have h1 : IsInvertibleAt (a'.comap g) ⟨y, hyV⟩ := (InvertibleIdealPullback.isInvertibleAt_comap_iff g a' _).2 (hy' _ hρg)
  obtain ⟨O, hyO, hO⟩ := isInvertibleAt_nhds V (a'.comap g) ⟨y, hyV⟩ h1
  have hec : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (a'.comap (O.ι ≫ g)) := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact InvertibleIdealPullback.isLocallyGeneratedByNonZeroDivisor_comap_of_isInvertibleAt O.ι (a'.comap g) fun o => hO _ o.2
  haveI := (hb'.pullback_snd_of_isOpenImmersion (O.ι ≫ g)).isIso_of_isLocallyGeneratedByNonZeroDivisor hec
  have hg2 : (inv (pullback.snd ρ' (O.ι ≫ g)) ≫ pullback.fst ρ' (O.ι ≫ g)) ≫ ρ' ≫ ρ = O.ι ≫ V.ι := by
    simp only [Category.assoc, pullback.condition_assoc, IsIso.inv_hom_id_assoc, hgρ]
  have hecK : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (K.comap (O.ι ≫ V.ι)) := by
    rw [← hg2, Scheme.IdealSheafData.comap_comp]
    exact hbK.1.comap_of_isOpenImmersion _
  exact InvertibleIdealPullback.isInvertibleAt_of_isLocallyGeneratedByNonZeroDivisor_comap (O.ι ≫ V.ι) K hecK ⟨⟨y, hyV⟩, hyO⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

end InvertibleAt
