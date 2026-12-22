module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslation
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CharacterExpansion
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffsInAdjoin
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TorusPresentationPreservation

@[expose] public section

section TorusActionOnCubePositiveCharacteristic

section TorusCharacterRename

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties
universe u

section
variable {n m : ℕ}

lemma rename_characterInt (e : Fin n ↪ Fin m) (l : Fin n → ℤ) (L : Fin m → ℤ)
    (h1 : ∀ a, L (e a) = l a) (h0 : ∀ b ∉ Set.range e, L b = 0) :
    rename e (characterInt l : MvPowerSeries (Fin n) ℤ) = (characterInt L : MvPowerSeries (Fin m) ℤ) := by
  have hu : ∀ a, Units.map (rename (R := ℤ) e).toMonoidHom (oneAddXUnit a) = oneAddXUnit (e a) :=
    fun a => Units.ext (by simp [oneAddXUnit_val, rename_X])
  have key : Units.map (rename (R := ℤ) e).toMonoidHom (characterInt l) = characterInt L := by
    rw [characterInt, characterInt, map_prod]
    simp only [map_zpow, hu]
    exact Fintype.prod_of_injective e e.injective _ _ (fun b hb => by rw [h0 b hb, zpow_zero])
      (fun a => by rw [h1])
  have := congrArg Units.val key
  simpa using this

lemma map_rename_character {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S) (e : Fin n ↪ Fin m)
    (l : Fin n → ℤ) (L : Fin m → ℤ) (h1 : ∀ a, L (e a) = l a) (h0 : ∀ b ∉ Set.range e, L b = 0) :
    map i (rename e (character R l)) = character S L := by
  ext d
  rw [coeff_map, coeff_character]
  by_cases hd : d ∈ Set.range (Finsupp.mapDomain e)
  · obtain ⟨d', rfl⟩ := hd
    rw [← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_rename, coeff_character, ← rename_characterInt e l L h1 h0,
      coeff_embDomain_rename, map_intCast]
  · rw [coeff_rename_eq_zero _ _ hd, ← rename_characterInt e l L h1 h0, coeff_rename_eq_zero _ _ hd]
    simp

lemma character_single {R : Type*} [CommRing R] (b : Fin n) :
    character R (Pi.single b 1 : Fin n → ℤ) = 1 + X b := by
  classical
  have : characterInt (Pi.single b 1 : Fin n → ℤ) = oneAddXUnit b := by
    rw [characterInt, Fintype.prod_eq_single b (fun c hc => by simp [hc])]
    simp
  rw [character, this, oneAddXUnit_val]
  simp

end

lemma coeff_map_rename_mem_image {σ τ : Type*} {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S) (e : σ ↪ τ)
    (F : MvPowerSeries σ R) (M : Set R) (h0 : (0 : R) ∈ M) (hF : ∀ d, coeff d F ∈ M) (d : τ →₀ ℕ) :
    coeff d (map i (rename e F)) ∈ i '' M := by
  rw [coeff_map]
  by_cases hd : d ∈ Set.range (Finsupp.mapDomain e)
  · obtain ⟨d', rfl⟩ := hd
    rw [← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_rename]
    exact ⟨_, hF d', rfl⟩
  · rw [coeff_rename_eq_zero _ _ hd]
    exact ⟨0, h0, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube

end TorusCharacterRename

section BaseTorusEmbedding

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties
universe u

variable {k : Type u} [Field k]

def baseTorusEmbedding (A B : LocalizedFrame k) {ι : Type} (hA : A.c.tor.N = A.j) (hB : B.c.tor.N = B.j) (σ : Fin B.j ≃ Fin A.j ⊕ ι) :
    Fin A.c.tor.N ↪ Fin B.c.tor.N :=
  ⟨fun a => Fin.cast hB.symm (σ.symm (Sum.inl (Fin.cast hA a))), by
    intro a b h
    simpa using h⟩

lemma baseTorusEmbedding_apply (A B : LocalizedFrame k) {ι : Type} (hA : A.c.tor.N = A.j) (hB : B.c.tor.N = B.j) (σ : Fin B.j ≃ Fin A.j ⊕ ι)
    (a : Fin A.c.tor.N) : baseTorusEmbedding A B hA hB σ a = Fin.cast hB.symm (σ.symm (Sum.inl (Fin.cast hA a))) := rfl

def cubeWeight {B : LocalizedFrame k} {ι : Type} {jA : ℕ} (hB : B.c.tor.N = B.j) (σ : Fin B.j ≃ Fin jA ⊕ ι) (l : Fin jA → ℤ) (e : ι → ℤ) :
    Fin B.c.tor.N → ℤ := fun b => Sum.elim l e (σ (Fin.cast hB b))

open Classical in
theorem exists_expansion_compatible_of_isCube (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (N : ι → ℕ)
    (hc : IsCube A B i v N) : ∃ (hB : B.c.tor.N = B.j) (σ : Fin B.j ≃ Fin A.j ⊕ ι) (e : Fin A.c.tor.N ↪ Fin B.c.tor.N),
      (∀ f, B.c.tor.τ (i f) = map i.toRingHom (rename e (A.c.tor.τ f))) ∧
      (∀ a, v a ∈ B.F.G.pc (fun b => Sum.elim 0 (Pi.single a 1) (σ b))) ∧
      (∀ l, ∀ g ∈ B.F.G.pc l, B.c.tor.τ g = C g * character B.K (fun b => l (Fin.cast hB b))) := by
  classical
  obtain ⟨hA, τA⟩ := expansion_eq_of_isTorusPresentation A.c.isTor
  obtain ⟨hB, τB⟩ := expansion_eq_of_isTorusPresentation B.c.isTor
  obtain ⟨σ, hw⟩ := hc.wt
  refine ⟨hB, σ, baseTorusEmbedding A B hA hB σ, ?_, ?_, τB⟩
  · let ψ : A.K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin B.c.tor.N) B.K :=
      { toRingHom := (MvPowerSeries.map i.toRingHom).comp ((rename (baseTorusEmbedding A B hA hB σ)).toRingHom.comp
          A.c.tor.τ.toRingHom)
        commutes' := fun c => by
          simp [MvPowerSeries.algebraMap_apply] }
    have hφψ : (B.c.tor.τ.comp (i.restrictScalars (⊥ : Subfield k))) = ψ := by
      refine algHom_ext_primeField_of_eqOn_component A.F.G _ ψ (fun l f hf => ?_)
      have hif : i f ∈ B.F.G.pc (fun b => Sum.elim l 0 (σ b)) := by
        have := hw l 0 f hf
        simpa using this
      change B.c.tor.τ (i f) = map i.toRingHom (rename (baseTorusEmbedding A B hA hB σ) (A.c.tor.τ f))
      rw [τB _ _ hif, τA _ _ hf, map_mul, map_mul, rename_C, map_C,
        map_rename_character i.toRingHom (baseTorusEmbedding A B hA hB σ) _ (cubeWeight hB σ l 0)]
      · rfl
      · intro a; simp [cubeWeight, baseTorusEmbedding_apply]
      · intro b hb
        simp only [cubeWeight]
        rcases h : σ (Fin.cast hB b) with a' | a'
        · exfalso; apply hb
          refine ⟨Fin.cast hA.symm a', ?_⟩
          rw [baseTorusEmbedding_apply, Fin.cast_cast, Fin.cast_eq_self, ← h, Equiv.symm_apply_apply, Fin.cast_cast,
            Fin.cast_eq_self]
        · simp
    intro f
    exact congrArg (fun φ : A.K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin B.c.tor.N) B.K => φ f) hφψ
  · intro a
    have := hw 0 (Pi.single a 1) 1 A.F.G.one
    rw [map_one, one_mul, Fintype.prod_eq_single a (fun b hb => by simp [hb])] at this
    simpa using this

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube

end BaseTorusEmbedding

section TorusActionOnCubePositiveCharacteristic

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties
universe u

theorem torusActsOnCube_of_finiteCharPos (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : TorusActsOnCube k := by
  intro A B i ι _ v N hc
  classical
  obtain ⟨hB, σ, e, hτ, hv, τB⟩ := exists_expansion_compatible_of_isCube A B i v N hc
  refine ⟨fun f S hS d => ?_, fun R m ⟨u, hu, hu1, hm⟩ => ?_, ?_⟩
  · rw [hτ]
    exact coeff_map_rename_mem_image i.toRingHom e _ (S : Set A.K) S.zero_mem hS d
  · refine ⟨map i.toRingHom (rename e u), fun d => ?_, ?_, ?_⟩
    · obtain ⟨x, hx, hx'⟩ := coeff_map_rename_mem_image i.toRingHom e u (R : Set A.K) R.zero_mem hu d
      exact Subalgebra.mem_map.mpr ⟨x, hx, hx'⟩
    · rw [constantCoeff_map, constantCoeff_rename, hu1, map_one]
    · rw [hτ, hm, map_mul, map_mul, rename_C, map_C]
      rfl
  · let s : ι → Fin B.c.tor.N := fun a => Fin.cast hB.symm (σ.symm (Sum.inr a))
    refine ⟨s, fun a b h => by simpa [s] using h, fun a => ?_⟩
    rw [τB _ _ (hv a)]
    congr 1
    have hfun : (fun b : Fin B.c.tor.N =>
        Sum.elim (0 : Fin A.j → ℤ) (Pi.single a (1 : ℤ)) (σ (Fin.cast hB b))) =
        (Pi.single (s a) 1 : Fin B.c.tor.N → ℤ) := by
      funext b
      by_cases hb : b = s a
      · subst hb
        simp [s]
      · rw [Pi.single_apply, if_neg hb]
        rcases h : σ (Fin.cast hB b) with a' | a'
        · rfl
        · simp only [Sum.elim_inr, Pi.single_apply]
          rw [if_neg]
          rintro rfl
          apply hb
          simp only [s]
          rw [← h, Equiv.symm_apply_apply, Fin.cast_cast, Fin.cast_eq_self]
    rw [hfun, character_single]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube

end TorusActionOnCubePositiveCharacteristic

end TorusActionOnCubePositiveCharacteristic

section FractionSubalgebraComap

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

lemma hasCoeffsIn_mul {z : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F)
    (hG : HasCoeffsIn (z : Set K) G) : HasCoeffsIn (z : Set K) (F * G) := fun d => by
  classical
  rw [coeff_mul]
  exact z.sum_mem fun p _ => z.mul_mem (hF _) (hG _)

lemma hasCoeffsIn_pow {z : Subalgebra k K} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (n : ℕ) :
    HasCoeffsIn (z : Set K) (F ^ n) := by
  classical
  induction n with
  | zero =>
    intro d
    rw [pow_zero, coeff_one]
    split_ifs
    · exact z.one_mem
    · exact z.zero_mem
  | succ n ih =>
    rw [pow_succ]
    exact hasCoeffsIn_mul ih hF

lemma hasCoeffsIn_C {z : Subalgebra k K} {c : K} (hc : c ∈ z) : HasCoeffsIn (z : Set K) (C c : MvPowerSeries σ K) :=
  fun d => by
    classical
    rw [coeff_C]
    split_ifs
    · exact hc
    · exact z.zero_mem

lemma isFractionSubalgebra_mono {A A' : Subalgebra k K} (h : IsFractionSubalgebra A) (hle : A ≤ A') : IsFractionSubalgebra A' := fun x => by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := h x
  exact ⟨a, hle ha, b, hle hb, hb0, rfl⟩

def fractionField (A : Subalgebra k K) : IntermediateField k K where
  carrier := {x | ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨a', ha', b', hb', hb0', rfl⟩
    exact ⟨a * a', A.mul_mem ha ha', b * b', A.mul_mem hb hb', mul_ne_zero hb0 hb0', by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨a', ha', b', hb', hb0', rfl⟩
    exact ⟨a * b' + b * a', A.add_mem (A.mul_mem ha hb') (A.mul_mem hb ha'), b * b', A.mul_mem hb hb',
      mul_ne_zero hb0 hb0', by rw [div_add_div _ _ hb0 hb0']⟩
  algebraMap_mem' := fun c => ⟨algebraMap k K c, A.algebraMap_mem c, 1, A.one_mem, one_ne_zero, by rw [div_one]⟩
  inv_mem' := by
    rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    by_cases ha0 : a = 0
    · exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by simp [ha0]⟩
    · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩

lemma isFractionSubalgebra_of_adjoin_eq_top {K' : Type u} [Field K'] [Algebra k K'] (i : K →ₐ[k] K') {ι : Type} (v : ι → K')
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (x : Subalgebra k K) (hx : IsFractionSubalgebra x)
    (A : Subalgebra k K') (hxA : ∀ f ∈ x, i f ∈ A) (hv : ∀ a, v a ∈ A) : IsFractionSubalgebra A := by
  intro y
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ fractionField A := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx f
      exact ⟨i a, hxA a ha, i b, hxA b hb, (map_ne_zero i).mpr hb0, by rw [map_div₀]⟩
    · exact ⟨v a, hv a, 1, A.one_mem, one_ne_zero, by rw [div_one]⟩
  rw [hgen] at hle
  exact hle (IntermediateField.mem_top (x := y))

lemma isPoint_of_mem_variety {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨⟨s, -, -, hs, hWs⟩, -⟩ := hW
  rw [hWs] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hs A hA, hRA⟩

lemma isOpenIn_self {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) : IsOpenIn W W := by
  refine ⟨subset_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hs, hWs⟩, -⟩ := hW
  have hR' := hR
  rw [hWs] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  refine ⟨A, hs A hA, hRA, ?_⟩
  rw [hWs]
  exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA

lemma hasCenter_of_dominates {w : SeminormPoint k K} {z R : Subalgebra k K} (hw : w.HasCenterOn z) (hd : Dominates z R) : w.HasCenterOn R := by
  refine ⟨hd.1.trans hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hw.2 f (hd.1 hf)).2]
  constructor
  · intro h hu
    exact h ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro h hu
    exact (hd.2 ⟨hf, h⟩).2 hu

end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K')

lemma isUnitIn_comap {z : Subalgebra k K'} {f : K} (h : IsUnitIn z (i f)) : IsUnitIn (z.comap i) f := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun hf => h2 (by rw [hf, map_zero]), ?_⟩
  change i f⁻¹ ∈ z
  rwa [map_inv₀]

lemma isLocalSubalgebra_comap {z : Subalgebra k K'} (hz : IsLocalSubalgebra z) : IsLocalSubalgebra (z.comap i) := by
  intro f hf
  rcases hz (i f) hf with h | h
  · exact Or.inl (isUnitIn_comap i h)
  · right
    apply isUnitIn_comap i
    rwa [map_sub, map_one]

lemma dominates_comap {z : Subalgebra k K'} {x : Subalgebra k K} (hd : Dominates z (x.map i)) :
    Dominates (z.comap i) x := by
  refine ⟨fun f hf => hd.1 (Subalgebra.mem_map.mpr ⟨f, hf, rfl⟩),
    fun f ⟨hfx, hfu⟩ => ⟨hd.1 (Subalgebra.mem_map.mpr ⟨f, hfx, rfl⟩), ?_⟩⟩
  intro ⟨h1, h2, h3⟩
  have hmap : ¬ IsUnitIn (x.map i) (i f) := by
    rintro ⟨-, h0, hinv⟩
    obtain ⟨g, hg, hgi⟩ := Subalgebra.mem_map.mp hinv
    rw [← map_inv₀] at hgi
    have := i.toRingHom.injective hgi
    subst this
    exact hfu ⟨hfx, fun hf0 => h0 (by rw [hf0, map_zero]), hg⟩
  have := hd.2 ⟨Subalgebra.mem_map.mpr ⟨f, hfx, rfl⟩, hmap⟩
  exact this.2 ⟨h1, (map_ne_zero i).mpr h2, by rw [← map_inv₀]; exact h3⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube

end FractionSubalgebraComap

section TubeMembership

section BoundaryIdealPrincipal

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma dominates_trans {a b c : Subalgebra k K} (h1 : Dominates a b) (h2 : Dominates b c) : Dominates a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

lemma le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact fun a ha => Algebra.subset_adjoin (Or.inl ha)

lemma le_normalization (A : Subalgebra k K) : A ≤ GlobalPresentations.normalization A := fun a ha =>
  Algebra.subset_adjoin (show IsIntegral A a from _root_.isIntegral_algebraMap (x := (⟨a, ha⟩ : A)))

lemma mem_of_mem_spec_normalization {A R : Subalgebra k K} (h : R ∈ spec (GlobalPresentations.normalization A)) {f : K} (hf : f ∈ A) : f ∈ R :=
  le_of_mem_spec h (le_normalization A hf)

lemma exists_boundaryIdeal_eq_spanIn_singleton (hI : IdealSheafProperties k) {j : ℕ} {F : TorusVarietyWithBoundary k K j} (hpp : BoundaryIdealPrincipal F) {x : Subalgebra k K} (hx : x ∈ F.X) :
    ∃ g, g ∈ x ∧ g ≠ 0 ∧ F.π x = spanIn x {g} := by
  obtain ⟨g, hg⟩ := hpp x hx
  obtain ⟨hsub, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hI.at_pt (isOpenIn_self F.var) F.idl hx
  have hgπ : g ∈ F.π x := by rw [hg]; exact Submodule.subset_span rfl
  refine ⟨g, hsub hgπ, ?_, hg⟩
  rintro rfl
  have hf : f ∈ F.π x := by rw [hT]; exact Submodule.subset_span hfT
  rw [hg] at hf
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hf
  exact hf0 (by rw [← ha, smul_zero])

lemma div_mem_of_forall_toFun_le (hV : ValuativeCriterion k) {z : Subalgebra k K} (hz : IsPoint z) {c j : K}
    (h : ∀ w : SeminormPoint k K, w.R = ⊤ → w.HasCenterOn z → w.v c ≤ w.v j) : c / j ∈ z := by
  refine (hV.mem hz).mpr fun w hw hc => ?_
  have hm : ∀ x y : K, w.v (x * y) = w.v x * w.v y := fun x y => w.mul x (by rw [hw]; trivial) y (by rw [hw]; trivial)
  by_cases hj : j = 0
  · rw [hj, div_zero]
    have h0 : w.v 0 = 0 := (w.supp 0 (by rw [hw]; trivial)).mpr (fun h => h.2.1 rfl)
    rw [h0]; exact zero_le_one
  · rw [div_eq_mul_inv, hm]
    have h1 : w.v j * w.v j⁻¹ = 1 := by rw [← hm, mul_inv_cancel₀ hj, w.one]
    calc w.v c * w.v j⁻¹ ≤ w.v j * w.v j⁻¹ := mul_le_mul_of_nonneg_right (h w hw hc) (w.nonneg _)
      _ = 1 := h1

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

lemma hasCoeffsIn_expansion_div (hS : PowerSeriesMapProperties k) (τ : PowerSeriesHom k K σ) (z : Subalgebra k K) {j f : K} (hj : j ≠ 0)
    (hjc : ∀ d, coeff d (τ j) / j ∈ z) (hfc : ∀ d, coeff d (τ f) / j ∈ z) (hτj : constantCoeff (τ j) = j) :
    HasCoeffsIn (z : Set K) (τ (f / j)) := by
  set u : MvPowerSeries σ K := fun d => coeff d (τ j) / j with hu
  set F' : MvPowerSeries σ K := fun d => coeff d (τ f) / j with hF'
  have hτj' : τ j = C j * u := by
    ext d; rw [coeff_C_mul]; change _ = j * (coeff d (τ j) / j); field_simp
  have hτf : τ f = C j * F' := by
    ext d; rw [coeff_C_mul]; change _ = j * (coeff d (τ f) / j); field_simp
  have hu1 : constantCoeff u = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change coeff 0 (τ j) / j = 1
    rw [coeff_zero_eq_constantCoeff_apply, hτj, div_self hj]
  have hτ : τ f = τ (f / j) * τ j := by rw [← map_mul, div_mul_cancel₀ f hj]
  have hF'u : F' = τ (f / j) * u := by
    have e : C j * F' = C j * (τ (f / j) * u) := by rw [← hτf, hτ, hτj']; ring
    have hC : C j⁻¹ * C j = (1 : MvPowerSeries σ K) := by rw [← map_mul, inv_mul_cancel₀ hj, map_one]
    calc F' = C j⁻¹ * C j * F' := by rw [hC, one_mul]
      _ = C j⁻¹ * (C j * (τ (f / j) * u)) := by rw [mul_assoc, e]
      _ = _ := by rw [← mul_assoc, hC, one_mul]
  obtain ⟨hinv, hmul⟩ := hS.coefIn_inv (R := z) (F := u) (fun d => hjc d)
    (by rw [hu1]; exact ⟨z.one_mem, one_ne_zero, by rw [inv_one]; exact z.one_mem⟩)
  have : τ (f / j) = F' * u⁻¹ := by rw [hF'u, mul_assoc, hmul, mul_one]
  rw [this]
  exact hasCoeffsIn_mul (fun d => hfc d) hinv

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube

end BoundaryIdealPrincipal

section BallPresentationCoefficients

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma hasCoeffsIn_expansion_of_isBallPresentation (hF : BallTranslationProperties k) (i : K →ₐ[k] K') (π : IdealSheaf k K) (y : Subalgebra k K) (z : Subalgebra k K') (T : K')
    (p : LocalPresentation k K') (hy : IsPoint y) (hπ : π y ⊆ y) (hπ0 : ∃ f ∈ π y, f ≠ 0) (hp : IsBallPresentation i π y ![T] T p)
    (hyz : y.map i ≤ z) (hT : T ∈ z) :
    (∀ f ∈ y, HasCoeffsIn (z : Set K') (p.τ (i f))) ∧
    ∀ m ∈ monomials π y, ∃ U : MvPowerSeries (Fin p.N) K', HasCoeffsIn (z : Set K') U ∧ constantCoeff U = 1 ∧
      p.τ (i m) = C (i m) * U := by
  obtain ⟨c, e, hb⟩ := (hF.pres_iff i T π y p).mp hp
  obtain ⟨⟨τ₀, hL⟩, -⟩ := hF.pt π y c hy hπ hπ0
  have hcoef := hF.coef i T _ _ τ₀ p e hL.move hL.tr hL.sep hb
  refine ⟨fun f hf d => ?_, fun m hm => ?_⟩
  · rw [hcoef]
    exact z.mul_mem (z.pow_mem hT _) (hyz (Subalgebra.mem_map.mpr ⟨_, hL.keeps f hf _, rfl⟩))
  · obtain ⟨u, hu, hu1, hτm⟩ := hL.scales m hm
    let U : MvPowerSeries (Fin p.N) K' :=
      fun d => T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) u)
    have hUd : ∀ d, coeff d U = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) u) :=
      fun d => rfl
    refine ⟨U, fun d => ?_, ?_, ?_⟩
    · rw [hUd]
      exact z.mul_mem (z.pow_mem hT _) (hyz (Subalgebra.mem_map.mpr ⟨_, hu _, rfl⟩))
    · rw [← coeff_zero_eq_constantCoeff_apply]
      rw [hUd, map_zero, pow_zero, one_mul, Finsupp.equivMapDomain_zero,
        coeff_zero_eq_constantCoeff_apply, hu1, map_one]
    · ext d
      rw [coeff_C_mul, hcoef, hτm, coeff_C_mul, map_mul]
      rw [hUd]
      ring

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube

end BallPresentationCoefficients

section TubeMembership

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k : Type u} [Field k]

lemma one_mem_boundaryIdeal_top (hI : IdealSheafProperties k) (hVar : VarietyProperties k) (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι]
    (v : ι → B.K) (N : ι → ℕ) (hc : IsCube A B i v N) : (1 : B.K) ∈ B.F.π ⊤ := by
  have htopB : (⊤ : Subalgebra k B.K) ∈ B.F.X := hVar.top B.F.var
  have htopA : (⊤ : Subalgebra k A.K) ∈ A.F.X := hVar.top A.F.var
  obtain ⟨g, -, hg0, hg⟩ := exists_boundaryIdeal_eq_spanIn_singleton hI A.pp htopA
  rw [hc.π_eq _ htopB]
  have hgmem : i g ∈ {g' | ∃ R ∈ A.F.X, Dominates ⊤ (R.map i) ∧ ∃ f ∈ A.F.π R, g' = i f} := by
    refine ⟨⊤, htopA, ⟨le_top, ?_⟩, g, by rw [hg]; exact Submodule.subset_span rfl, rfl⟩
    rintro f ⟨hf, hfu⟩
    refine ⟨Algebra.mem_top, fun hu => hfu ⟨hf, hu.2.1, ?_⟩⟩
    obtain ⟨a, -, rfl⟩ := Subalgebra.mem_map.mp hf
    exact Subalgebra.mem_map.mpr ⟨a⁻¹, Algebra.mem_top, map_inv₀ i a⟩
  have hig : i g ≠ 0 := (map_ne_zero i).mpr hg0
  have hone : (1 : B.K) = ((⟨(i g)⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra k B.K)) • i g) := by
    rw [Subalgebra.smul_def]
    exact (inv_mul_cancel₀ hig).symm
  rw [hone]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hgmem)

lemma mem_tube_of_hasCenter (hI : IdealSheafProperties k) (hVar : VarietyProperties k) (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι]
    (v : ι → B.K) (N : ι → ℕ) (hc : IsCube A B i v N) {z : Subalgebra k B.K} (w : SeminormPoint k B.K) (hw : w.R = ⊤)
    (hcz : w.HasCenterOn z) : w ∈ B.F.tube {z} :=
  ⟨by rw [hw]; exact hVar.top B.F.var, by rw [hw]; exact one_mem_boundaryIdeal_top hI hVar A B i v N hc,
    z, Set.mem_singleton z, hcz⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube

end TubeMembership

end TubeMembership

section BallTranslationPreservesPoints

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

theorem ballsPreservePoints_of_ballTranslationProperties (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hF : BallTranslationProperties k) (hK : PreservationProperties k) (hS : PowerSeriesMapProperties k)
    (hV : ValuativeCriterion k) (hP : ValuativePointProperties k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hB : SubalgebraSpecProperties k) (hN : NormalizedBlowupProperties k) : BallsPreservePoints k := by
  intro A B i T N s V Cf c J' hBS H z hz y hy hzy p hp
  have hzPt : IsPoint z := isPoint_of_mem_variety Cf.var hz
  have hzLoc : IsLocalSubalgebra z := (hB.pt hzPt).1
  obtain ⟨R₀, hR₀, j, hj, hj0, _, rfl, hzspec, hzR₀⟩ := hBS.loc.op.1 hz
  have hR₀' := hR₀
  rw [hBS.cube.X_eq] at hR₀'
  obtain ⟨x, hx, hR₀x, hR₀spec⟩ := hR₀'
  obtain ⟨x', hx', _, _, _, _, _, _, hyx'⟩ := hBS.op.1 hy
  have hyPt : IsPoint y := isPoint_of_mem_variety (hN.var A.F.var hBS.st.1.1).1 (hBS.op.1 hy)
  have hyLoc : IsLocalSubalgebra y := (hB.pt hyPt).1
  have hxx' : x' = x :=
    hVar.dom_eq A.F.var hx' hx (isLocalSubalgebra_comap i hzLoc) (dominates_trans (dominates_comap i hzy) hyx')
      (dominates_comap i (dominates_trans hzR₀ hR₀x))
  rw [hxx'] at hyx'
  obtain ⟨g₀, hg₀x, hg₀0, hπx⟩ := exists_boundaryIdeal_eq_spanIn_singleton hI A.pp hx
  have hxy : x ≤ y := hyx'.1
  have hπy : A.boundaryIdeal y = spanIn y {g₀} := by
    show pullback A.F.X A.F.π y = _
    rw [hI.pull_at A.F.var hx hyLoc hyx', hπx, TorusPresentationProperties.spanIn_spanIn hxy]
  have hg₀y : g₀ ∈ y := hxy hg₀x
  have hspan_sub : spanIn y {g₀} ⊆ y := by
    intro f hf
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hf
    rw [Subalgebra.smul_def]; exact y.mul_mem a.2 hg₀y
  have hπy_sub : A.boundaryIdeal y ⊆ y := by rw [hπy]; exact hspan_sub
  have hπy0 : ∃ f ∈ A.boundaryIdeal y, f ≠ 0 := ⟨g₀, by rw [hπy]; exact Submodule.subset_span rfl, hg₀0⟩
  have hg₀mono : g₀ ∈ monomials A.boundaryIdeal y :=
    ⟨hg₀y, hg₀0, fun f hf => ⟨hπy_sub hf, 1, by rw [pow_one]; rwa [hπy] at hf⟩⟩
  have hR₀z : R₀ ≤ z := hzR₀.1
  have hTz : T ∈ z := hR₀z (mem_of_mem_spec_normalization hR₀spec (Algebra.subset_adjoin (Or.inl (Or.inr ⟨(), rfl⟩))))
  have hT0 : T ≠ 0 := hBS.cube.indep.ne_zero ()
  have hyz : y.map i ≤ z := hzy.1
  obtain ⟨hcoefy, hscale⟩ := hasCoeffsIn_expansion_of_isBallPresentation hF i A.boundaryIdeal y z T p hyPt hπy_sub hπy0 hp hyz hTz
  have hτT : p.τ T = C T := by have := p.apply_radius; rwa [hp.1] at this
  have hTinv : p.τ T⁻¹ = C T⁻¹ := by
    have h1 : p.τ T⁻¹ * C T = 1 := by rw [← hτT, ← map_mul, inv_mul_cancel₀ hT0, map_one]
    calc p.τ T⁻¹ = p.τ T⁻¹ * (C T * C T⁻¹) := by rw [← map_mul, mul_inv_cancel₀ hT0, map_one, mul_one]
      _ = (p.τ T⁻¹ * C T) * C T⁻¹ := by ring
      _ = C T⁻¹ := by rw [h1, one_mul]
  have h2 : Submodule.span x (A.F.π x) = Submodule.span x {g₀} := by rw [hπx]; exact Submodule.span_eq _
  have hpowN : g₀ ^ N ∈ powIdeal A.F.π N x := by
    show g₀ ^ N ∈ ((Submodule.span x (A.F.π x)) ^ N : Submodule x A.K)
    rw [h2, Submodule.span_pow, Set.singleton_pow]; exact Submodule.subset_span rfl
  have hgen : ∀ f ∈ ((x.map i : Set B.K) ∪ Set.range (fun _ : Unit => T) ∪
      ⋃ a : Unit, (fun f => i f / T) '' powIdeal A.F.π N x), HasCoeffsIn (z : Set B.K) (p.τ f) := by
    rintro f ((hf | ⟨_, rfl⟩) | hf)
    · obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.mp hf
      exact hcoefy a (hxy ha)
    · rw [hτT]; exact hasCoeffsIn_C hTz
    · simp only [Set.mem_iUnion] at hf
      obtain ⟨-, a, ha, rfl⟩ := hf
      obtain ⟨b, hb⟩ : ∃ b : x, b • g₀ ^ N = a := by
        have : a ∈ Submodule.span x {g₀ ^ N} := by
          rw [← Set.singleton_pow, ← Submodule.span_pow, ← h2]; exact ha
        exact Submodule.mem_span_singleton.mp this
      rw [Subalgebra.smul_def, smul_eq_mul] at hb
      have hmemgen : i (g₀ ^ N) / T ∈ z := hR₀z (mem_of_mem_spec_normalization hR₀spec
        (Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.mpr ⟨(), g₀ ^ N, hpowN, rfl⟩))))
      obtain ⟨U, hU, -, hτg⟩ := hscale g₀ hg₀mono
      have hia : i a / T = i b * i g₀ ^ N * T⁻¹ := by rw [← hb, map_mul, map_pow, div_eq_mul_inv]
      have heq : p.τ (i a / T) = C (i (g₀ ^ N) / T) * (p.τ (i b) * U ^ N) := by
        rw [hia, map_mul, map_mul, map_pow, hτg, hTinv, map_pow, div_eq_mul_inv, map_mul, map_pow]
        ring
      rw [heq]
      exact hasCoeffsIn_mul (hasCoeffsIn_C hmemgen) (hasCoeffsIn_mul (hcoefy b (hxy b.2)) (hasCoeffsIn_pow hU N))
  have hA₀frac : IsFractionSubalgebra (Algebra.adjoin k ((x.map i : Set B.K) ∪ Set.range (fun _ : Unit => T) ∪
      ⋃ a : Unit, (fun f => i f / T) '' powIdeal A.F.π N x)) :=
    isFractionSubalgebra_of_adjoin_eq_top i (fun _ : Unit => T) hBS.cube.gen x (hB.pt (isPoint_of_mem_variety A.F.var hx)).2.2.1 _
      (fun f hf => Algebra.subset_adjoin (Or.inl (Or.inl (Subalgebra.mem_map.mpr ⟨f, hf, rfl⟩))))
      (fun _ => Algebra.subset_adjoin (Or.inl (Or.inr ⟨(), rfl⟩)))
  have hR₀keep : ∀ f ∈ R₀, HasCoeffsIn (z : Set B.K) (p.τ f) :=
    hF.into p.τ _ R₀ z p.id0 hzPt hA₀frac (hK.hasCoeffsIn_of_mem_adjoin (by (intro c; first | exact Subalgebra.algebraMap_mem _ c | exact Or.inl (Subalgebra.algebraMap_mem _ c) | exact Or.inl (Or.inl (Subalgebra.algebraMap_mem _ c)) | exact ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl (Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩) | exact _root_.Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.isIntegral_algebraMap _ c)) p.τ hgen) hR₀spec hR₀z
  obtain ⟨hJsub, -, T₀, hT₀fin, ⟨t₀, ht₀, -⟩, hT₀⟩ := hI.at_pt (isOpenIn_self B.F.var) hBS.loc.st.1.1 hR₀
  have hT₀sub : T₀ ⊆ R₀ := fun t ht => hJsub (by rw [hT₀]; exact Submodule.subset_span ht)
  have hdivz : ∀ f ∈ J' R₀, f / j ∈ z := fun f hf =>
    mem_of_mem_spec_normalization hzspec (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))
  have hval : ∀ w : SeminormPoint k B.K, w.R = ⊤ → w.HasCenterOn z → ∀ f ∈ J' R₀, ∀ d, w.v (coeff d (p.τ f)) ≤ w.v j := by
    intro w hw hcz f hf d
    have hwt : w ∈ B.F.tube {z} := mem_tube_of_hasCenter hI hVar A B i _ _ hBS.cube w hw hcz
    have hg := H z hz y hy hzy p hp w hwt R₀ hR₀ hzR₀ f hf
    have h1 : w.v (coeff d (p.τ f)) ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (p.τ f) :=
      le_ciSup (f := fun d => w.v (coeff d (p.τ f)))
        ⟨1, by rintro _ ⟨d', rfl⟩; exact (hcz.2 _ (hR₀keep f (hJsub hf) d')).1⟩ d
    obtain ⟨⟨g, hgT, hgn⟩, -⟩ := hP.norm B.F.var hR₀ (hasCenter_of_dominates hcz hzR₀) hT₀fin ⟨t₀, ht₀⟩ hT₀sub hT₀
    have hgJ : g ∈ J' R₀ := by rw [hT₀]; exact Submodule.subset_span hgT
    have h3 : w.v g ≤ w.v j := by
      have hm := w.mul (g / j) (by rw [hw]; trivial) j (by rw [hw]; trivial)
      rw [div_mul_cancel₀ g hj0] at hm
      rw [hm]
      calc w.v (g / j) * w.v j ≤ 1 * w.v j :=
            mul_le_mul_of_nonneg_right (hcz.2 _ (hdivz g hgJ)).1 (w.nonneg j)
        _ = w.v j := one_mul _
    have : B.idealNorm J' w = w.v g := hgn
    linarith
  have hdc : ∀ f ∈ J' R₀, ∀ d, coeff d (p.τ f) / j ∈ z := fun f hf d =>
    div_mem_of_forall_toFun_le hV hzPt (fun w hw hcz => hval w hw hcz f hf d)
  have hgen2 : ∀ f ∈ (R₀ : Set B.K) ∪ (fun f => f / j) '' J' R₀, HasCoeffsIn (z : Set B.K) (p.τ f) := by
    rintro f (hf | ⟨f, hf, rfl⟩)
    · exact hR₀keep f hf
    · exact hasCoeffsIn_expansion_div hS p.τ z hj0 (hdc j hj) (hdc f hf) (p.id0 j)
  have hA₁frac : IsFractionSubalgebra (Algebra.adjoin k ((R₀ : Set B.K) ∪ (fun f => f / j) '' J' R₀)) :=
    isFractionSubalgebra_mono (hB.pt (isPoint_of_mem_variety B.F.var hR₀)).2.2.1 (fun f hf => Algebra.subset_adjoin (Or.inl hf))
  exact hF.into p.τ _ z z p.id0 hzPt hA₁frac (hK.hasCoeffsIn_of_mem_adjoin (by (intro c; first | exact Subalgebra.algebraMap_mem _ c | exact Or.inl (Subalgebra.algebraMap_mem _ c) | exact Or.inl (Or.inl (Subalgebra.algebraMap_mem _ c)) | exact ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl (Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩) | exact _root_.Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.isIntegral_algebraMap _ c)) p.τ hgen2) hzspec le_rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube

end BallTranslationPreservesPoints

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

open Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem torusActsOnCube : TorusActsOnCube k :=
  TorusActsOnCube.torusActsOnCube_of_finiteCharPos k

theorem ballsPreservePoints_of_ballTranslationProperties (hF : BallTranslationProperties k) (hK : PreservationProperties k) (hS : PowerSeriesMapProperties k) (hV : ValuativeCriterion k) (hP : ValuativePointProperties k) (hVar : VarietyProperties k)
    (hI : IdealSheafProperties k) (hB : SubalgebraSpecProperties k) (hN : NormalizedBlowupProperties k) : BallsPreservePoints k :=
  Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube.ballsPreservePoints_of_ballTranslationProperties k hF hK hS hV hP hVar hI hB hN

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
