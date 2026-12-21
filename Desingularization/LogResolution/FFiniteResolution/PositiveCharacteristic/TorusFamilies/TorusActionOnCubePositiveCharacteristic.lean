module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslation
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CharacterExpansion
public import Mathlib.RingTheory.MvPowerSeries.Rename

@[expose] public section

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
