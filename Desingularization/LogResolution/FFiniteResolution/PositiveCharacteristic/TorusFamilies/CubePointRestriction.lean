module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeConditions

@[expose] public section

section CenterComap

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointRestriction
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma isUnitIn_comap_iff (i : K →ₐ[k] K') (S : Subalgebra k K') (x : K) :
    IsUnitIn (S.comap i) x ↔ IsUnitIn S (i x) := by
  unfold IsUnitIn
  simp only [Subalgebra.mem_comap, map_inv₀, ne_eq, map_eq_zero]

def comap (i : K →ₐ[k] K') (u : GlobalPresentations.SeminormPoint k K') : GlobalPresentations.SeminormPoint k K where
  R := u.R.comap i
  v f := u.v (i f)
  junk x hx := u.junk _ (fun h => hx ((Subalgebra.mem_comap _ _ _).2 h))
  nonneg x := u.nonneg _
  one := by show u.v (i 1) = 1; rw [map_one]; exact u.one
  mul x hx y hy := by
    show u.v (i (x * y)) = u.v (i x) * u.v (i y)
    rw [map_mul]; exact u.mul _ ((Subalgebra.mem_comap _ _ _).1 hx) _ ((Subalgebra.mem_comap _ _ _).1 hy)
  add x hx y hy := by
    show u.v (i (x + y)) ≤ max (u.v (i x)) (u.v (i y))
    rw [map_add]; exact u.add _ ((Subalgebra.mem_comap _ _ _).1 hx) _ ((Subalgebra.mem_comap _ _ _).1 hy)
  triv c := by show u.v (i (algebraMap k K c)) ≤ 1; rw [AlgHom.commutes]; exact u.triv c
  supp x hx := by
    show u.v (i x) = 0 ↔ ¬ IsUnitIn (u.R.comap i) x
    rw [u.supp _ ((Subalgebra.mem_comap _ _ _).1 hx), isUnitIn_comap_iff]

lemma comap_hasCenter (i : K →ₐ[k] K') (u : GlobalPresentations.SeminormPoint k K') {R : Subalgebra k K} {R' : Subalgebra k K'}
    (hu : u.HasCenterOn R') (hd : Dominates R' (R.map i)) : (comap i u).HasCenterOn R := by
  obtain ⟨hle, hv⟩ := hu
  obtain ⟨hmap, hnon⟩ := hd
  have hmem : ∀ f ∈ R, i f ∈ R' := fun f hf => hmap (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩)
  refine ⟨fun f hf => (Subalgebra.mem_comap _ _ _).2 (hle (hmem f hf)), fun f hf => ?_⟩
  obtain ⟨h1, h2⟩ := hv (i f) (hmem f hf)
  refine ⟨h1, ?_⟩
  show u.v (i f) < 1 ↔ ¬ IsUnitIn R f
  rw [h2]
  constructor
  · intro hn hU
    refine hn ⟨hmem f hf, ?_, ?_⟩
    · rw [ne_eq, map_eq_zero]; exact hU.2.1
    · rw [← map_inv₀]; exact hmem _ hU.2.2
  · intro hn
    have hnu : i f ∈ nonUnitsIn (R.map i) := by
      refine ⟨Subalgebra.mem_map.2 ⟨f, hf, rfl⟩, fun hU => hn ⟨hf, ?_, ?_⟩⟩
      · intro h0; exact hU.2.1 (by rw [h0, map_zero])
      · obtain ⟨g, hg, hgi⟩ := Subalgebra.mem_map.1 hU.2.2
        have hgi' : i g = i f⁻¹ := by rw [hgi, map_inv₀]
        have : g = f⁻¹ := RingHom.injective (i : K →+* K') hgi'
        rw [← this]; exact hg
    exact (hnon hnu).2

lemma apply_mem_span_image (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (h : R.map i ≤ R')
    (T : Set K) (x : K) (hx : x ∈ Submodule.span R T) : i x ∈ Submodule.span R' (i '' T) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx =>
    have hr : i r ∈ R' := h (Subalgebra.mem_map.2 ⟨r, r.2, rfl⟩)
    have : i (r • x) = (⟨i r, hr⟩ : R') • i x := by
      change i ((r : K) * x) = i r * i x
      rw [map_mul]
    rw [this]; exact Submodule.smul_mem _ _ hx

lemma spanIn_image_spanIn (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (h : R.map i ≤ R')
    (T : Set K) : spanIn R' (i '' spanIn R T) = spanIn R' (i '' T) := by
  apply Set.Subset.antisymm
  · refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact apply_mem_span_image i h T x hx
  · exact SetLike.coe_subset_coe.2 (Submodule.span_mono (Set.image_mono Submodule.subset_span))

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointRestriction

end CenterComap

section CubePointRestriction

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointRestriction
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma idealNorm_congr {W : BirationalSpace k K} {J J' : IdealSheaf k K} (w : GlobalPresentations.SeminormPoint k K) (h : ∀ R ∈ W, J R = J' R) :
    idealNorm W J w = idealNorm W J' w := by
  unfold idealNorm
  congr 1
  ext t
  constructor <;> rintro ⟨R, hR, hc, f, hf, rfl⟩
  · exact ⟨R, hR, hc, f, by rw [← h R hR]; exact hf, rfl⟩
  · exact ⟨R, hR, hc, f, by rw [h R hR]; exact hf, rfl⟩

lemma idealNorm_pullbackIdeal_eq_idealNorm_comap (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hP : ValuativePointProperties k) (i : K →ₐ[k] K') {X : BirationalSpace k K} {X' : BirationalSpace k K'}
    (hX : IsNormalSeparatedVariety X) (hX' : IsNormalSeparatedVariety X') {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J) (u : GlobalPresentations.SeminormPoint k K')
    {R : Subalgebra k K} {R' : Subalgebra k K'} (hR : R ∈ X) (hR' : R' ∈ X') (huc : u.HasCenterOn R')
    (hdom : Dominates R' (R.map i)) (hpull : pullbackIdeal i X J R' = spanIn R' (i '' J R)) :
    idealNorm X' (pullbackIdeal i X J) u = idealNorm X J (comap i u) := by
  have hopen : IsOpenIn X X := ⟨subset_rfl, fun R hR => hV.pt hX hR⟩
  obtain ⟨hJR, -, T, hTfin, ⟨f, hfT, hf0⟩, hJT⟩ := hI.at_pt hopen hJ hR
  have hTR : T ⊆ R := fun t ht => hJR (by rw [hJT]; exact Submodule.subset_span ht)
  have hwc := comap_hasCenter i u huc hdom
  have hpJ : pullbackIdeal i X J R' = spanIn R' (i '' T) := by
    rw [hpull, hJT, spanIn_image_spanIn i hdom.1]
  have hT'R : i '' T ⊆ R' := by
    rintro _ ⟨t, ht, rfl⟩
    exact hdom.1 (Subalgebra.mem_map.2 ⟨t, hTR ht, rfl⟩)
  obtain ⟨⟨g, hg, hA⟩, hAle⟩ := hP.norm hX hR hwc hTfin ⟨f, hfT⟩ hTR hJT
  obtain ⟨⟨_, ⟨t, ht, rfl⟩, hB⟩, hBle⟩ :=
    hP.norm hX' hR' huc (hTfin.image i) ⟨i f, f, hfT, rfl⟩ hT'R hpJ
  apply le_antisymm
  · rw [hB]
    exact hAle t (by rw [hJT]; exact Submodule.subset_span ht)
  · rw [hA]
    exact hBle (i g) (by rw [hpJ]; exact Submodule.subset_span ⟨g, hg, rfl⟩)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointRestriction

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointRestriction
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubePointRestriction_of_valuativePointProperties (hUniqueCubeCenter : ExistsUniqueCenterOfMemMonomialCube k) (hCubeBlowupLiesOver : CubeBlowupLiesOver k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hP : ValuativePointProperties k) (hN : NormalizedBlowupProperties k) :
    CubePointRestriction k := by
  intro A B i ι _ v N hc u hu
  have hqv : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  have hcen := hUniqueCubeCenter i ι v N A.F.X A.F.π hqv A.F.var A.F.idl A.pp
  obtain ⟨huR, hu1, R', hR', huc⟩ := hu
  have huR' : u.R ∈ monomialCube i A.F.X A.F.π v N := by rw [← hc.X_eq]; exact huR
  have hR'' : R' ∈ monomialCube i A.F.X A.F.π v N := by rw [← hc.X_eq]; exact hR'
  have h1 : (1 : B.K) ∈ pullbackIdeal i A.F.X A.F.π u.R := by rw [← hc.π_eq u.R huR]; exact hu1
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, -, hlast⟩ := hcen u.R huR'
  obtain ⟨h1R₀, hspec⟩ := hlast h1
  obtain ⟨hwX, hle⟩ := (hV.gen A.F.var hR₀).1 hspec
  obtain ⟨R, hR, hdom, -, -, -, -, hpull, -, -⟩ := hcen R' hR''
  have hnorm : ∀ J, IsCoherentIdeal A.space J → B.idealNorm (pullbackIdeal i A.space J) u = A.idealNorm J (comap i u) := fun J hJ =>
    idealNorm_pullbackIdeal_eq_idealNorm_comap hV hI hP i A.F.var B.F.var hJ u hR hR' huc hdom (hpull J)
  refine ⟨comap i u, ⟨hwX, ?_, R, hR, comap_hasCenter i u huc hdom⟩, ⟨rfl, fun _ => rfl⟩, ?_, hnorm, ?_⟩
  · show (1 : A.K) ∈ A.F.π (u.R.comap i)
    rw [hI.gen A.F.var A.F.idl hR₀ hwX hle]
    exact Submodule.subset_span h1R₀
  · show idealNorm B.F.X B.F.π u = idealNorm A.F.X A.F.π (comap i u)
    rw [idealNorm_congr u hc.π_eq]
    exact hnorm A.F.π A.F.idl
  · intro s hs y y' hy hy'
    obtain ⟨hyn, hyc⟩ := hy
    obtain ⟨hy'n, hy'c⟩ := hy'
    have hy'n' : y' ∈ normalizedBlowup (monomialCube i A.F.X A.F.π v N) (pullbackIdeal i A.F.X s) := by
      rw [← hc.X_eq]; exact hy'n
    obtain ⟨y₀, hy₀, hd, -⟩ := hCubeBlowupLiesOver i ι v N A.F hqv A.pp s hs y' hy'n'
    have hvar := (hN.var A.F.var hs.1).1
    have := hP.cen_uniq hvar hyn hy₀ hyc (comap_hasCenter i u hy'c hd)
    subst this
    exact hd
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end CubePointRestriction
