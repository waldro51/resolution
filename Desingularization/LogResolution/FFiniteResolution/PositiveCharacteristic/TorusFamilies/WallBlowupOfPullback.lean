module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WallQuotientModel

@[expose] public section

section UnitMultiplesOfSpans

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PrincipalNormalizedBlowups
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_comap_iff (i : K →ₐ[k] K') (R' : Subalgebra k K') (x : K) :
    IsUnitIn (R'.comap i) x ↔ IsUnitIn R' (i x) := by
  simp only [IsUnitIn, Subalgebra.mem_comap, map_inv₀, ne_eq, map_eq_zero]

theorem isUnitIn_of_dominates {R' R : Subalgebra k K} (h : Dominates R' R) {x : K} (hx : IsUnitIn R x) : IsUnitIn R' x :=
  ⟨h.1 hx.1, hx.2.1, h.1 hx.2.2⟩

theorem isUnitIn_of_dominates_of_mem {R' R : Subalgebra k K} (h : Dominates R' R) {x : K} (hx : x ∈ R)
    (hu : IsUnitIn R' x) : IsUnitIn R x := by
  by_contra hn
  exact (h.2 ⟨hx, hn⟩).2 hu

theorem dominates_trans {R'' R' R : Subalgebra k K} (h1 : Dominates R'' R') (h2 : Dominates R' R) :
    Dominates R'' R :=
  ⟨h2.1.trans h1.1, fun _ hx => h1.2 (h2.2 hx)⟩

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem dominates_map_of_dominates_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K}
    (h : Dominates (R'.comap i) R) : Dominates R' (R.map i) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    exact h.1 hx
  · rintro y ⟨hy, hn⟩
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    have hxR : x ∈ nonUnitsIn R := by
      refine ⟨hx, fun hu => hn ⟨hy, (map_ne_zero i).2 hu.2.1, ?_⟩⟩
      exact Subalgebra.mem_map.2 ⟨x⁻¹, hu.2.2, map_inv₀ i x⟩
    have h2 := h.2 hxR
    exact ⟨h2.1, fun hu => h2.2 ((isUnitIn_comap_iff i R' x).2 hu)⟩

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K}
    (h : Dominates R' (R.map i)) : Dominates (R'.comap i) R := by
  refine ⟨fun x hx => h.1 (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩), ?_⟩
  rintro x ⟨hx, hn⟩
  have hnm : ¬ IsUnitIn (R.map i) (i x) := by
    intro hu
    obtain ⟨y, hy, hyx⟩ := Subalgebra.mem_map.1 hu.2.2
    have hyx' : y = x⁻¹ := i.toRingHom.injective (show i y = i x⁻¹ by rw [hyx, map_inv₀])
    refine hn ⟨hx, fun h0 => hu.2.1 (by rw [h0, map_zero]), hyx' ▸ hy⟩
  have h2 := h.2 ⟨Subalgebra.mem_map.2 ⟨x, hx, rfl⟩, hnm⟩
  exact ⟨h2.1, fun hu => h2.2 ((isUnitIn_comap_iff i R' x).1 hu)⟩

theorem mem_spanIn_singleton {R : Subalgebra k K} {x y : K} : x ∈ spanIn R {y} ↔ ∃ c ∈ R, x = c * y := by
  simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, c.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩

theorem mem_spanIn_singleton_iff_div_mem {R : Subalgebra k K} {x y : K} (hy : y ≠ 0) : x ∈ spanIn R {y} ↔ x / y ∈ R := by
  rw [mem_spanIn_singleton]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rwa [mul_div_assoc, div_self hy, mul_one]
  · intro h
    exact ⟨x / y, h, by rw [div_mul_cancel₀ x hy]⟩

theorem spanIn_subset_spanIn {R R' : Subalgebra k K} (hle : R ≤ R') {T T' : Set K} (hT : T ⊆ spanIn R' T') :
    spanIn R T ⊆ spanIn R' T' := by
  intro x hx
  simp only [spanIn, SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem z hz => exact hT hz
  | zero => exact (Submodule.span R' T').zero_mem
  | add a b _ _ ha hb => exact (Submodule.span R' T').add_mem ha hb
  | smul c a _ ha => exact (Submodule.span R' T').smul_mem (⟨(c : K), hle c.2⟩ : R') ha

theorem subset_spanIn {R : Subalgebra k K} {T : Set K} : T ⊆ spanIn R T :=
  Submodule.subset_span

theorem mul_mem_spanIn_singleton_mul {R : Subalgebra k K} {x z y₁ y₂ : K} (hx : x ∈ spanIn R {y₁}) (hz : z ∈ spanIn R {y₂}) :
    x * z ∈ spanIn R {y₁ * y₂} := by
  rw [mem_spanIn_singleton] at *
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hz
  exact ⟨c * d, R.mul_mem hc hd, by ring⟩

theorem spanIn_singleton_eq_unit_mul {R : Subalgebra k K} {c x : K} (hc : IsUnitIn R c) : spanIn R {x} = spanIn R {c * x} := by
  ext z
  rw [mem_spanIn_singleton, mem_spanIn_singleton]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d * c⁻¹, R.mul_mem hd hc.2.2, by field_simp [hc.2.1]⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d * c, R.mul_mem hd hc.1, by ring⟩

theorem isUnitIn_div_of_spanIn_eq {R : Subalgebra k K} {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : spanIn R {x} = spanIn R {y}) : IsUnitIn R (x / y) := by
  have h1 : x ∈ spanIn R {y} := h ▸ subset_spanIn rfl
  have h2 : y ∈ spanIn R {x} := h.symm ▸ subset_spanIn rfl
  rw [mem_spanIn_singleton_iff_div_mem hy] at h1
  rw [mem_spanIn_singleton_iff_div_mem hx] at h2
  exact ⟨h1, div_ne_zero hx hy, by rwa [inv_div]⟩

end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem normalization_le_of_isNormal (hb : SubalgebraSpecProperties k) {A P : Subalgebra k K} (hAP : A ≤ P) (hP : IsNormal P) :
    GlobalPresentations.normalization A ≤ P := by
  unfold GlobalPresentations.normalization
  refine Algebra.adjoin_le ?_
  intro x hx
  apply hP
  rw [hb.normal_val]
  intro O hO hPO
  exact (hb.normal_val.1 hx) O hO (hAP.trans hPO)

theorem map_normalization_le (hb : SubalgebraSpecProperties k) (i : K →ₐ[k] K') {E : Subalgebra k K} {Q : Subalgebra k K'}
    (hE : E.map i ≤ Q) (hQ : IsNormal Q) : (GlobalPresentations.normalization E).map i ≤ Q := by
  unfold GlobalPresentations.normalization
  rw [AlgHom.map_adjoin]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨x, hx, rfl⟩
  apply hQ
  rw [hb.normal_val]
  intro O hO hQO
  have hval : IsValuationSubalgebra (O.comap i) := fun y => by
    rcases hO (i y) with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [Subalgebra.mem_comap, map_inv₀] using h)
  have hEO : E ≤ O.comap i := fun y hy => hQO (hE (Subalgebra.mem_map.2 ⟨y, hy, rfl⟩))
  exact (hb.normal_val.1 hx) _ hval hEO

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PrincipalNormalizedBlowups

end UnitMultiplesOfSpans

section NormalizedBlowupMembership

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PrincipalNormalizedBlowups
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem le_normalization (A : Subalgebra k K) : A ≤ GlobalPresentations.normalization A := fun x hx =>
  Algebra.subset_adjoin (show IsIntegral A x from isIntegral_algebraMap (x := (⟨x, hx⟩ : A)))

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (R'.comap i) := by
  intro x hx
  rcases h (i x) hx with hu | hu
  · exact Or.inl ((isUnitIn_comap_iff i R' x).2 hu)
  · exact Or.inr ((isUnitIn_comap_iff i R' (1 - x)).2 (by simpa using hu))

theorem pullbackIdeal_subset_of_dominates (i : K →ₐ[k] K') (X : BirationalSpace k K) (J : IdealSheaf k K) {R R' : Subalgebra k K'}
    (h : Dominates R' R) : pullbackIdeal i X J R ⊆ pullbackIdeal i X J R' := by
  unfold pullbackIdeal
  refine spanIn_subset_spanIn h.1 ?_
  rintro _ ⟨R1, hR1, hd, f, hf, rfl⟩
  exact subset_spanIn ⟨R1, hR1, dominates_trans h hd, f, hf, rfl⟩

theorem pullbackIdeal_subset_span_singleton (hv : VarietyProperties k) (i : K →ₐ[k] K') {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) (J : IdealSheaf k K)
    {R1 : Subalgebra k K} {R R' : Subalgebra k K'} (hR1 : R1 ∈ X) (hloc : IsLocalSubalgebra (R'.comap i))
    (h1 : Dominates R' (R1.map i)) (hRR' : Dominates R' R) {y : K'}
    (hJ : ∀ f ∈ J R1, i f ∈ spanIn R' {y}) : pullbackIdeal i X J R ⊆ spanIn R' {y} := by
  unfold pullbackIdeal
  refine spanIn_subset_spanIn hRR'.1 ?_
  rintro _ ⟨R2, hR2, hd, f, hf, rfl⟩
  have : R2 = R1 := hv.dom_eq hX hR2 hR1 hloc (dominates_comap_of_dominates_map i (dominates_trans hRR' hd))
    (dominates_comap_of_dominates_map i h1)
  subst this
  exact hJ f hf

theorem mem_normalizedBlowup_of_le_span_singleton (hb : SubalgebraSpecProperties k) (hn : NormalizedBlowupProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K}
    {R' R C T : Subalgebra k K} {S : Set K} {j : K} (hW : IsNormalSeparatedVariety W) (hC : GlobalPresentations.IsAffineChart C) (hCW : spec C ⊆ W)
    (hRC : R ∈ spec C) (hS : IsGeneratedOn C J S) (hSf : S.Finite) (hRR' : Dominates R' R) (hloc : IsLocalSubalgebra R')
    (hnorm : IsNormal R') (hj : j ∈ J R) (hj0 : j ≠ 0) (hJ : J R ⊆ spanIn R' {j}) (hT : R' ∈ spec T)
    (hTQ : ∀ Q : Subalgebra k K, R ≤ Q → IsNormal Q → Dominates R' Q → (∀ x ∈ J R, x / j ∈ Q) → T ≤ Q) :
    R' ∈ normalizedBlowup W J := by
  have hJR : J R = spanIn R S := hS.2 R hRC
  have hSJ : S ⊆ J R := hJR ▸ subset_spanIn
  have hspan : spanIn R' S = spanIn R' {j} := by
    apply Set.Subset.antisymm
    · exact spanIn_subset_spanIn le_rfl (fun s hs => hJ (hSJ hs))
    · refine spanIn_subset_spanIn le_rfl ?_
      rintro _ rfl
      exact spanIn_subset_spanIn hRR'.1 subset_spanIn (hJR ▸ hj)
  obtain ⟨t, htS, ht0, ht⟩ := hb.gen_of_princ hloc hj0 hspan
  have hjt : spanIn R' {j} = spanIn R' {t} := hspan.symm.trans ht
  have hut : IsUnitIn R' (j / t) := isUnitIn_div_of_spanIn_eq hj0 ht0 hjt
  have hCR : C ≤ R := ((hb.spec_iff).1 hRC).2.1
  have hSt : ∀ s ∈ S, s / t ∈ R' := fun s hs =>
    (mem_spanIn_singleton_iff_div_mem ht0).1 (ht ▸ (subset_spanIn hs : s ∈ spanIn R' S))
  have hSN : ∀ s ∈ S, s / t ∈ normalizedBlowupChart C S t := fun s hs =>
    le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩))
  have hCN : C ≤ normalizedBlowupChart C S t := fun x hx => le_normalization _ (Algebra.subset_adjoin (Or.inl hx))
  have hNc : GlobalPresentations.IsAffineChart (normalizedBlowupChart C S t) := (hn.blc_chart hC hSf).1
  have hNR' : normalizedBlowupChart C S t ≤ R' := by
    refine normalization_le_of_isNormal hb (Algebra.adjoin_le ?_) hnorm
    rintro x (hx | ⟨s, hs, rfl⟩)
    · exact hRR'.1 (hCR hx)
    · exact hSt s hs
  obtain ⟨Q, ⟨hQN, hdomQ⟩, -⟩ := hb.centre hloc hNR'
  have hQpt : IsPoint Q := ⟨_, hNc, hQN⟩
  obtain ⟨-, hQnorm, -⟩ := hb.pt hQpt
  have hNQ : normalizedBlowupChart C S t ≤ Q := ((hb.spec_iff).1 hQN).2.1
  have hRQ : R ≤ Q := by
    intro y hy
    obtain ⟨a, ha, b, hbC, hbu, rfl⟩ := ((hb.spec_iff).1 hRC).2.2 y hy
    have hbQ : IsUnitIn Q b := isUnitIn_of_dominates_of_mem hdomQ (hNQ (hCN hbC)) (isUnitIn_of_dominates hRR' hbu)
    rw [div_eq_mul_inv]
    exact Q.mul_mem (hNQ (hCN ha)) hbQ.2.2
  have hsQ : ∀ x ∈ J R, x / t ∈ Q := by
    intro x hx
    rw [hJR] at hx
    have : spanIn R S ⊆ spanIn Q {t} :=
      spanIn_subset_spanIn hRQ (fun s hs => (mem_spanIn_singleton_iff_div_mem ht0).2 (hNQ (hSN s hs)))
    exact (mem_spanIn_singleton_iff_div_mem ht0).1 (this hx)
  have hjtQ : IsUnitIn Q (j / t) := isUnitIn_of_dominates_of_mem hdomQ (hsQ j hj) hut
  have hJQ : ∀ x ∈ J R, x / j ∈ Q := by
    intro x hx
    have e : x / j = x / t * (j / t)⁻¹ := by field_simp
    rw [e]
    exact Q.mul_mem (hsQ x hx) hjtQ.2.2
  have hTQ' := hTQ Q hRQ hQnorm hdomQ hJQ
  have h1 : R' ∈ spec Q := hb.mid hT hTQ' hdomQ.1
  have h2 : R' ∈ spec (normalizedBlowupChart C S t) := hb.trans hQN h1
  exact ((hn.charts hW hCW hS).2 ⟨t, htS, ht0, h2⟩).1

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PrincipalNormalizedBlowups

end NormalizedBlowupMembership

section NormalizationOfUnitAdjoin

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PrincipalNormalizedBlowups
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem normalization_adjoin_unit_le (hb : SubalgebraSpecProperties k) (i : K →ₐ[k] K') {R1 : Subalgebra k K} {rR1 : Set K} {h : K}
    {R R' Q : Subalgebra k K'} {P : Set K'} {j u : K'}
    (hRq : R'.comap i ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k ((R1 : Set K) ∪ (fun f => f / h) '' rR1))))
    (hR1R : R1.map i ≤ R) (hRQ : R ≤ Q) (hQ : IsNormal Q) (hdom : Dominates R' Q) (hj0 : j ≠ 0)
    (hP : ∀ x ∈ P, x / j ∈ Q) (hr : ∀ f ∈ rR1, i (f / h) * j ∈ P) (hu : u * j ∈ P) (huU : IsUnitIn R' u) :
    GlobalPresentations.normalization (Algebra.adjoin k (i '' (R'.comap i : Set K) ∪ {u, u⁻¹})) ≤ Q := by
  have hPQ : ∀ y, y * j ∈ P → y ∈ Q := fun y hy => by
    have hmem := hP _ hy
    rwa [mul_div_assoc, div_self hj0, mul_one] at hmem
  have huQ : u ∈ Q := hPQ u hu
  have hDQ : (GlobalPresentations.normalization (Algebra.adjoin k ((R1 : Set K) ∪ (fun f => f / h) '' rR1))).map i ≤ Q := by
    refine map_normalization_le hb i ?_ hQ
    rw [AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx | ⟨f, hf, rfl⟩, rfl⟩
    · exact hRQ (hR1R (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩))
    · exact hPQ _ (hr f hf)
  refine normalization_le_of_isNormal hb (Algebra.adjoin_le ?_) hQ
  rintro x (⟨y, hy, rfl⟩ | rfl | rfl)
  · obtain ⟨a, ha, b, hbD, hbu, rfl⟩ := ((hb.spec_iff).1 hRq).2.2 y hy
    have haQ : i a ∈ Q := hDQ (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩)
    have hbQ : i b ∈ Q := hDQ (Subalgebra.mem_map.2 ⟨b, hbD, rfl⟩)
    have hbU : IsUnitIn Q (i b) := isUnitIn_of_dominates_of_mem hdom hbQ ((isUnitIn_comap_iff i R' b).1 hbu)
    rw [map_div₀, div_eq_mul_inv]
    exact Q.mul_mem haQ hbU.2.2
  · exact huQ
  · exact (isUnitIn_of_dominates_of_mem hdom huQ huU).2.2

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PrincipalNormalizedBlowups

end NormalizationOfUnitAdjoin

section WallBlowupOfPullback

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PrincipalNormalizedBlowups
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem wallIsBlowupOfPullback_of_wallIdealsPrincipal (hWP : WallIdealsPrincipal k) (hTP : WallPointIsTorsorLocalization k) (hCF : CubeProperties k) (hb : SubalgebraSpecProperties k)
    (hv : VarietyProperties k) (hI : IdealSheafProperties k) (hn : NormalizedBlowupProperties k) : WallIsBlowupOfPullback k := by
  intro A B i μ N M a b Ξ hcube hM ha hbS hΞ r hr hall R' hR'
  have hAX : IsNormalSeparatedVariety A.space := A.F.var
  have hBX : IsNormalSeparatedVariety B.space := B.F.var
  have hΞI : IsCoherentIdeal B.space Ξ := hΞ.1.1
  have hR'nbl : R' ∈ normalizedBlowup B.space Ξ := hR'.1
  obtain ⟨C0, hC0, hR'C0, -⟩ := hv.pt (hn.var hBX hΞI).1 hR'nbl
  obtain ⟨hloc, hnorm, -⟩ := hb.pt ⟨C0, hC0, hR'C0⟩
  obtain ⟨R, hRX, -, -, -, -, -, -, hR'R⟩ := hR'nbl
  have hRX' : R ∈ monomialCube i A.F.X A.F.π (fun _ : Unit => μ) (fun _ => N) := hcube.X_eq ▸ hRX
  obtain ⟨R1', hR1'X, hRR1', -⟩ := hRX'
  obtain ⟨R1, hR1X, h, hh, hh0, D, hD, hRqD, hRqR1⟩ := hall R' hR'
  subst hD
  have hlocq : IsLocalSubalgebra (R'.comap i) := isLocalSubalgebra_comap i hloc
  have h1 : Dominates R' (R1.map i) := dominates_map_of_dominates_comap i hRqR1
  have hR1eq : R1' = R1 :=
    hv.dom_eq hAX hR1'X hR1X hlocq (dominates_comap_of_dominates_map i (dominates_trans hR'R hRR1')) hRqR1
  have hRR1 : Dominates R (R1.map i) := hR1eq ▸ hRR1'
  obtain ⟨f, g, hf0, hg0, hfa, hgb, hu, hpa, hpb⟩ :=
    hWP A B i μ N M a b Ξ hcube hM ha hbS hΞ R' hR'
  have hpa' : spanIn (R'.comap i) (a R1) = spanIn (R'.comap i) {f} :=
    (hI.pull_at hAX hR1X hlocq hRqR1).symm.trans hpa
  have hpb' : spanIn (R'.comap i) (b R1) = spanIn (R'.comap i) {g} :=
    (hI.pull_at hAX hR1X hlocq hRqR1).symm.trans hpb
  obtain ⟨f₁, hf₁a, hf₁0, hf₁⟩ := hb.gen_of_princ hlocq hf0 hpa'
  obtain ⟨g₁, hg₁b, hg₁0, hg₁⟩ := hb.gen_of_princ hlocq hg0 hpb'
  have hUf : IsUnitIn R' (i (f₁ / f)) :=
    (isUnitIn_comap_iff i R' _).1 (isUnitIn_div_of_spanIn_eq hf₁0 hf0 (hf₁.symm.trans hpa'))
  have hUg : IsUnitIn R' (i (g₁ / g)) :=
    (isUnitIn_comap_iff i R' _).1 (isUnitIn_div_of_spanIn_eq hg₁0 hg0 (hg₁.symm.trans hpb'))
  have hif0 : i f ≠ 0 := (map_ne_zero i).2 hf0
  have hig0 : i g ≠ 0 := (map_ne_zero i).2 hg0
  have hif₁0 : i f₁ ≠ 0 := (map_ne_zero i).2 hf₁0
  have hig₁0 : i g₁ ≠ 0 := (map_ne_zero i).2 hg₁0
  have hih0 : i h ≠ 0 := (map_ne_zero i).2 hh0
  have hfa₁ : pullbackIdeal i A.space a R' = spanIn R' {i f₁} := by
    rw [hfa, spanIn_singleton_eq_unit_mul hUf, map_div₀, div_mul_cancel₀ _ hif0]
  have hgb₁ : pullbackIdeal i A.space b R' = spanIn R' {i g₁} := by
    rw [hgb, spanIn_singleton_eq_unit_mul hUg, map_div₀, div_mul_cancel₀ _ hig0]
  have hu₁ : IsUnitIn R' (μ ^ M * i g₁ / i f₁) := by
    have e : μ ^ M * i g₁ / i f₁ = (μ ^ M * i g / i f) * i (g₁ / g) * (i (f₁ / f))⁻¹ := by
      rw [map_div₀, map_div₀]
      field_simp
    rw [e]
    exact isUnitIn_mul (isUnitIn_mul hu hUg) (isUnitIn_inv hUf)
  have hT := hTP A B i μ N M a b Ξ hcube hM ha hbS hΞ R' hR' f₁ g₁ hfa₁ hgb₁ hu₁
  have hCFi := hCF A B i Unit (fun _ => μ) (fun _ => N) hcube
  have hIr : IsCoherentIdeal B.space (pullbackIdeal i A.space r) := (hCFi.2.2.2.1 r hr).1.1
  have hIa : IsCoherentIdeal B.space (pullbackIdeal i A.space a) := (hCFi.2.2.2.1 a ha).1.1
  have hIb : IsCoherentIdeal B.space (pullbackIdeal i A.space b) := (hCFi.2.2.2.1 b hbS).1.1
  have hIμ : IsCoherentIdeal B.space (principalIdeal μ) := ((hCFi.2.2.2.2.2.1 ()).1).1.1
  have ep : (powIdeal (principalIdeal μ) M : IdealSheaf k B.K) = principalIdeal (μ ^ M) := by
    funext R0
    simp only [powIdeal, principalIdeal, spanIn, Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]
  have hIμM : IsCoherentIdeal B.space (principalIdeal (μ ^ M)) := ep ▸ (hI.ops hIμ hIμ).2.2.1 M
  have hIW : IsCoherentIdeal B.space (wallIdeal i A.space μ M a b) := (hI.ops (hI.ops hIμM hIb).1 hIa).2.1
  have hJ'I : IsCoherentIdeal B.space (mulIdeal (pullbackIdeal i A.space r) (wallIdeal i A.space μ M a b)) := (hI.ops hIr hIW).1
  obtain ⟨C, hC, hRC, hCX⟩ := hv.pt hBX hRX
  obtain ⟨S, hSf, hSC, -, hSgen⟩ := hJ'I C hC hCX
  have hgen : ∀ (J : IdealSheaf k A.K) (x : A.K), x ∈ J R1 → i x ∈ pullbackIdeal i A.space J R := fun J x hx =>
    subset_spanIn ⟨R1, hR1X, hRR1, x, hx, rfl⟩
  have hW1 : ∀ x ∈ pullbackIdeal i A.space a R, x ∈ wallIdeal i A.space μ M a b R := fun x hx =>
    subset_spanIn (Or.inr hx)
  have hW2 : ∀ x ∈ mulIdeal (principalIdeal (μ ^ M)) (pullbackIdeal i A.space b) R, x ∈ wallIdeal i A.space μ M a b R :=
    fun x hx => subset_spanIn (Or.inl hx)
  have hJ'gen : ∀ p ∈ pullbackIdeal i A.space r R, ∀ q ∈ wallIdeal i A.space μ M a b R,
      p * q ∈ mulIdeal (pullbackIdeal i A.space r) (wallIdeal i A.space μ M a b) R := fun p hp q hq =>
    subset_spanIn ⟨p, hp, q, hq, rfl⟩
  have hwW : μ ^ M * i g₁ ∈ wallIdeal i A.space μ M a b R :=
    hW2 _ (subset_spanIn ⟨μ ^ M, subset_spanIn rfl, i g₁, hgen b g₁ hg₁b, rfl⟩)
  have hj : i h * i f₁ ∈ mulIdeal (pullbackIdeal i A.space r) (wallIdeal i A.space μ M a b) R :=
    hJ'gen _ (hgen r h hh) _ (hW1 _ (hgen a f₁ hf₁a))
  have hDRq : _ ≤ R'.comap i := ((hb.spec_iff).1 hRqD).2.1
  have hpr : pullbackIdeal i A.space r R ⊆ spanIn R' {i h} := by
    refine pullbackIdeal_subset_span_singleton hv i hAX r hR1X hlocq h1 hR'R (fun f' hf' => ?_)
    rw [mem_spanIn_singleton_iff_div_mem hih0, ← map_div₀]
    exact hDRq (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f', hf', rfl⟩)))
  have hqw : wallIdeal i A.space μ M a b R ⊆ spanIn R' {i f₁} := by
    refine spanIn_subset_spanIn hR'R.1 ?_
    rintro q (hq | hq)
    · refine spanIn_subset_spanIn hR'R.1 ?_ hq
      rintro _ ⟨c, hc, d, hd, rfl⟩
      have hc' : c ∈ spanIn R' {μ ^ M} := spanIn_subset_spanIn hR'R.1 subset_spanIn hc
      have hd' : d ∈ spanIn R' {i g₁} := hgb₁ ▸ pullbackIdeal_subset_of_dominates i A.space b hR'R hd
      have hw : spanIn R' {i f₁} = spanIn R' {μ ^ M * i g₁} :=
        (spanIn_singleton_eq_unit_mul hu₁).trans (by rw [div_mul_cancel₀ _ hif₁0])
      rw [hw]
      exact mul_mem_spanIn_singleton_mul hc' hd'
    · exact hfa₁ ▸ pullbackIdeal_subset_of_dominates i A.space a hR'R hq
  have hJ : mulIdeal (pullbackIdeal i A.space r) (wallIdeal i A.space μ M a b) R ⊆ spanIn R' {i h * i f₁} := by
    refine spanIn_subset_spanIn hR'R.1 ?_
    rintro _ ⟨p, hp, q, hq, rfl⟩
    exact mul_mem_spanIn_singleton_mul (hpr hp) (hqw hq)
  refine mem_normalizedBlowup_of_le_span_singleton hb hn hBX hC hCX hRC ⟨hSC, hSgen⟩ hSf hR'R hloc hnorm hj
    (mul_ne_zero hih0 hif₁0) hJ hT
    (fun Q hRQ hQn hdQ hJQ =>
      normalization_adjoin_unit_le hb i hRqD hRR1.1 hRQ hQn hdQ (mul_ne_zero hih0 hif₁0) hJQ ?_ ?_ hu₁)
  · intro f' hf'
    have e : i (f' / h) * (i h * i f₁) = i f' * i f₁ := by
      rw [map_div₀]
      field_simp
    rw [e]
    exact hJ'gen _ (hgen r f' hf') _ (hW1 _ (hgen a f₁ hf₁a))
  · have e : μ ^ M * i g₁ / i f₁ * (i h * i f₁) = i h * (μ ^ M * i g₁) := by
      field_simp
    rw [e]
    exact hJ'gen _ (hgen r h hh) _ hwW
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end WallBlowupOfPullback
