module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IntegralUnitSeries
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LaurentMonomialMembership

@[expose] public section

section NormalizedBlowupChartCoeffs

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
namespace IntegralUnitSeries
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) := by
  refine ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, ?_⟩
  rw [mul_inv]
  exact R.mul_mem ha.2.2 hb.2.2

theorem isUnitIn_mono {R S : Subalgebra k K} (h : R ≤ S) {a : K} (ha : IsUnitIn R a) : IsUnitIn S a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem exists_mul_mem_of_mem_adjoin {U : Set K} {D : Subalgebra k K} (hU1 : (1 : K) ∈ U) (hUm : ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U)
    (hUD : U ⊆ D) {G : Set K} (hG : ∀ g ∈ G, ∃ u ∈ U, u * g ∈ D) : ∀ x ∈ Algebra.adjoin k G, ∃ u ∈ U, u * x ∈ D := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hG x hx
  | algebraMap c =>
    refine ⟨1, hU1, ?_⟩
    rw [one_mul]
    exact D.algebraMap_mem c
  | add x y _ _ hx hy =>
    obtain ⟨u, hu, hux⟩ := hx
    obtain ⟨v, hv, hvy⟩ := hy
    refine ⟨u * v, hUm _ hu _ hv, ?_⟩
    have e : u * v * (x + y) = v * (u * x) + u * (v * y) := by ring
    rw [e]
    exact D.add_mem (D.mul_mem (hUD hv) hux) (D.mul_mem (hUD hu) hvy)
  | mul x y _ _ hx hy =>
    obtain ⟨u, hu, hux⟩ := hx
    obtain ⟨v, hv, hvy⟩ := hy
    refine ⟨u * v, hUm _ hu _ hv, ?_⟩
    have e : u * v * (x * y) = (u * x) * (v * y) := by ring
    rw [e]
    exact D.mul_mem hux hvy

theorem hasCoeffsIn_of_mem_spec_normalizedBlowupChart (hB : SubalgebraSpecProperties k) (hCS : LogChartSaturatedBaseChange k) {π : IdealSheaf k K} {A' R : Subalgebra k K} {r c d : ℕ}
    {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hLC : IsLogChart π A' e Q y W a₀) (hR : R ∈ spec A')
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K) (hτ : IsTaylorMap (k := k) e y W 1 τ)
    (hτA : ∀ f ∈ A', HasCoeffsIn (A' : Set K) (τ f))
    {T : Set K} (hTf : T.Finite) (ex : K → (Fin r → ℤ)) (hex : ∀ t ∈ T, ex t ∈ Q ∧ t = laurentMonomial e (ex t))
    {s : K} (hs : s ∈ T) {R' : Subalgebra k K} (hR' : R' ∈ spec (normalizedBlowupChart R T s)) :
    ∀ x ∈ R', HasCoeffsIn (R' : Set K) (τ x) := by
  classical
  have hRloc : IsLocalizationOf A' R := (hB.spec_iff.mp hR).2
  have hR'loc : IsLocalizationOf (normalizedBlowupChart R T s) R' := (hB.spec_iff.mp hR').2
  obtain ⟨Gq, hGq⟩ := hLC.2.1
  let Q₁ : AddSubmonoid (Fin r → ℤ) :=
    AddSubmonoid.closure ((Gq : Set (Fin r → ℤ)) ∪ (fun t => ex t - ex s) '' T)
  have hQQ₁ : Q ≤ Q₁ := by
    rw [← hGq]
    exact AddSubmonoid.closure_mono Set.subset_union_left
  have hfin : ((Gq : Set (Fin r → ℤ)) ∪ (fun t => ex t - ex s) '' T).Finite :=
    Gq.finite_toSet.union (hTf.image _)
  have hQ₁fg : Q₁.FG := ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]⟩
  let Q' := LogBlowupPoints.saturation Q₁
  have hQQ' : Q ≤ Q' := le_trans hQQ₁ (LogBlowupPoints.le_saturation Q₁)
  let D := Algebra.adjoin k ((A' : Set K) ∪ {f | ∃ a ∈ Q', f = laurentMonomial e a})
  have hDn : IsNormal D := (hCS K π (fun _ => ({laurentMonomial e a₀} : Set K)) A' r c d e Q Q' y W a₀ hLC hQQ'
    (LogBlowupPoints.saturation_fg Q₁ hQ₁fg) (LogBlowupPoints.mem_saturation_of_nsmul_mem_saturation Q₁) (fun _ _ => rfl)).1
  have hA'D : A' ≤ D := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hmD : ∀ a ∈ Q', laurentMonomial e a ∈ D := fun a ha => Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)
  have hτD : ∀ f ∈ D, HasCoeffsIn (D : Set K) (τ f) := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨a, ha, rfl⟩
      · exact fun n => hA'D (hτA x hx n)
      · exact hasCoeffsIn_of_hasIntegralUnitSeries (hasIntegralUnitSeries_laurentMonomial e (fun i => Sum.inl i) hτ.2.1 a) D (hmD a ha)
    | algebraMap c => exact fun n => hA'D (hτA _ (A'.algebraMap_mem c) n)
    | add x y _ _ hx hy =>
      intro n
      rw [map_add, map_add]
      exact D.add_mem (hx n) (hy n)
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact CoefficientLifts.hasCoeffsIn_mul D hx hy
  let A₀ := Algebra.adjoin k ((R : Set K) ∪ (fun f => f / s) '' T)
  have hts : ∀ t ∈ T, t / s = laurentMonomial e (ex t - ex s) := by
    intro t ht
    have h1 := MonomialNonUnits.laurentMonomial_add e (ex t - ex s) (ex s)
    rw [sub_add_cancel] at h1
    conv_lhs => rw [(hex t ht).2, (hex s hs).2]
    rw [h1, mul_div_cancel_right₀ _ (MonomialNonUnits.laurentMonomial_ne_zero e _)]
  let U : Set K := {u | u ∈ A' ∧ IsUnitIn R u}
  have hU1 : (1 : K) ∈ U := ⟨A'.one_mem, MonomialNonUnits.isUnitIn_one R⟩
  have hUm : ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U := fun a ha b hb => ⟨A'.mul_mem ha.1 hb.1, isUnitIn_mul ha.2 hb.2⟩
  have hUD : U ⊆ D := fun u hu => hA'D hu.1
  have hA₀ : ∀ x ∈ A₀, ∃ u ∈ U, u * x ∈ D := by
    refine exists_mul_mem_of_mem_adjoin hU1 hUm hUD fun g hg => ?_
    rcases hg with hg | ⟨t, ht, rfl⟩
    · obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hRloc.2 g hg
      refine ⟨b, ⟨hb, hbu⟩, ?_⟩
      rw [mul_div_cancel₀ _ hbu.2.1]
      exact hA'D ha
    · refine ⟨1, hU1, ?_⟩
      rw [one_mul]
      show t / s ∈ D
      rw [hts t ht]
      exact hmD _ (LogBlowupPoints.le_saturation Q₁ (AddSubmonoid.subset_closure (Or.inr ⟨t, ht, rfl⟩)))
  have hBD : ∀ x ∈ normalizedBlowupChart R T s, ∃ u ∈ U, u * x ∈ D :=
    exists_mul_mem_of_mem_adjoin hU1 hUm hUD fun g hg => exists_mul_mem_of_isIntegral hB hDn U hU1 hUm hUD hA₀ hg
  have hRA₀ : (R : Set K) ⊆ A₀ := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hA₀B : ∀ x ∈ A₀, x ∈ normalizedBlowupChart R T s := fun x hx =>
    Algebra.subset_adjoin (isIntegral_algebraMap (R := A₀) (x := (⟨x, hx⟩ : A₀)))
  have hBR' : ∀ x ∈ normalizedBlowupChart R T s, x ∈ R' := fun x hx => hR'loc.1 hx
  have hRR' : R ≤ R' := fun x hx => hBR' x (hA₀B x (hRA₀ hx))
  have hA'R' : A' ≤ R' := le_trans hRloc.1 hRR'
  have hQ₁A₀ : ∀ a ∈ Q₁, laurentMonomial e a ∈ A₀ := by
    intro a ha
    induction ha using AddSubmonoid.closure_induction with
    | mem a ha =>
      rcases ha with ha | ⟨t, ht, rfl⟩
      · have haQ : a ∈ Q := by
          rw [← hGq]
          exact AddSubmonoid.subset_closure ha
        obtain ⟨-, hP, -⟩ := hLC.2.2.2.2.1
        exact hRA₀ (hRloc.1 (hP (Or.inl (Or.inl ⟨a, haQ, rfl⟩))))
      · rw [← hts t ht]
        exact Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩)
    | zero =>
      rw [MonomialNonUnits.laurentMonomial_zero]
      exact A₀.one_mem
    | add a b _ _ ha hb =>
      rw [MonomialNonUnits.laurentMonomial_add]
      exact A₀.mul_mem ha hb
  have hDR' : D ≤ R' := by
    refine Algebra.adjoin_le fun x hx => ?_
    rcases hx with hx | ⟨a, ha, rfl⟩
    · exact hA'R' hx
    · obtain ⟨n, hn, hna⟩ := ha
      refine hBR' _ (Algebra.subset_adjoin ?_)
      refine IsIntegral.of_pow hn ?_
      rw [← MonomialNonUnits.laurentMonomial_nsmul]
      exact isIntegral_algebraMap (R := A₀) (x := (⟨_, hQ₁A₀ _ hna⟩ : A₀))
  intro x hx
  refine hasCoeffsIn_of_isLocalizationOf hR'loc ?_ hτ.1 x hx
  intro b hb
  obtain ⟨u, ⟨huA, huR⟩, hub⟩ := hBD b hb
  exact TaylorRescaling.hasCoeffsIn_of_mul_eq R' (τ b) (τ u) (τ (u * b)) (fun n => hA'R' (hτA u huA n))
    (fun n => hDR' (hτD _ hub n)) (by rw [hτ.1]; exact isUnitIn_mono hRR' huR) (by rw [← map_mul, mul_comm])

end IntegralUnitSeries
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

end NormalizedBlowupChartCoeffs

section CoeffStableProductIdeals

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
namespace IntegralUnitSeries
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isOpenIn_self (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) : IsOpenIn W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem le_of_le_of_dominates (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R S₀ R' : Subalgebra k K}
    (hR : R ∈ W) (hS₀ : S₀ ∈ W) (hRR' : R ≤ R') (hR'l : IsLocalSubalgebra R') (hd : Dominates R' S₀) : R ≤ S₀ := by
  obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
  have hAR : IsLocalizationOf A R := (hB.spec_iff.mp hRA).2
  obtain ⟨R₁, ⟨hR₁A, hd₁⟩, -⟩ := hB.centre hR'l (le_trans hAR.1 hRR')
  have h1 : R₁ = S₀ := hV.dom_eq hW (hAW hR₁A) hS₀ hR'l hd₁ hd
  subst h1
  exact le_of_isLocalizationOf_of_dominates hAR hRR' (hB.spec_iff.mp hR₁A).2.1 hd₁

theorem spanIn_subset_of_subset {R : Subalgebra k K} {X : Set K} (h : X ⊆ R) : spanIn R X ⊆ R := by
  intro x hx
  have hx' : x ∈ Submodule.span R X := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 hy

theorem spanIn_subset_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (X : Set K) : spanIn R X ⊆ spanIn R' X := by
  rw [← spanIn_spanIn_of_le h X]; exact subset_spanIn _

theorem pullback_subset (hV : VarietyProperties k) (hI : IdealSheafProperties k) {X : BirationalSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalSeparatedVariety X)
    (hπ₀ : IsCoherentIdeal X π₀) {R : Subalgebra k K} : pullback X π₀ R ⊆ R := by
  refine spanIn_subset_of_subset ?_
  rintro f ⟨R₀, hR₀, hd, hf⟩
  exact hd.1 ((hI.at_pt (isOpenIn_self hV hX) hπ₀ hR₀).1 hf)

theorem pullback_subset_of_dominates (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {X V : BirationalSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalSeparatedVariety X)
    (hπ₀ : IsCoherentIdeal X π₀) (hVX : LiesOver V X) {R R₀ R' : Subalgebra k K} (hRR' : R ≤ R') (hR'l : IsLocalSubalgebra R')
    (hR₀ : R₀ ∈ V) (hd : Dominates R' R₀) : pullback X π₀ R ⊆ pullback X π₀ R' := by
  obtain ⟨R₀₀, hR₀₀, hd₀⟩ := hVX R₀ hR₀
  have hd' := dominates_trans hd hd₀
  have hG : {f | ∃ S ∈ X, Dominates R S ∧ f ∈ π₀ S} ⊆ pullback X π₀ R' := by
    rintro f ⟨S, hS, hdS, hf⟩
    have hle : S ≤ R₀₀ := le_of_le_of_dominates hB hV hX hS hR₀₀ (le_trans hdS.1 hRR') hR'l hd'
    have hf' : f ∈ π₀ R₀₀ := by
      rw [hI.gen hX hπ₀ hS hR₀₀ hle]; exact subset_spanIn _ hf
    exact subset_spanIn _ ⟨R₀₀, hR₀₀, hd', hf'⟩
  intro x hx
  have h1 := spanIn_subset_spanIn_of_le hRR' _ hx
  have h2 : spanIn R' {f | ∃ S ∈ X, Dominates R S ∧ f ∈ π₀ S} ⊆ spanIn R' (pullback X π₀ R') :=
    spanIn_mono hG
  have h3 : spanIn R' (pullback X π₀ R') = pullback X π₀ R' := spanIn_spanIn_of_le le_rfl _
  exact h3 ▸ h2 h1

theorem spanIn_pullback_subset_of_dominates (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {Xs V : BirationalSpace k K} {π₀ : IdealSheaf k K}
    (hX : IsNormalSeparatedVariety Xs) (hπ₀ : IsCoherentIdeal Xs π₀) (hVX : LiesOver V Xs) {R R₀ R' : Subalgebra k K} (hRR' : R ≤ R')
    (hR'l : IsLocalSubalgebra R') (hR₀ : R₀ ∈ V) (hd : Dominates R' R₀) : spanIn R (pullback Xs π₀ R) ⊆ pullback Xs π₀ R' := by
  intro x hx
  have h1 := spanIn_subset_spanIn_of_le hRR' _ hx
  have h2 := spanIn_mono (R := R') (pullback_subset_of_dominates hB hV hI hX hπ₀ hVX hRR' hR'l hR₀ hd) h1
  have h3 : spanIn R' (pullback Xs π₀ R') = pullback Xs π₀ R' := spanIn_spanIn_of_le le_rfl _
  exact h3 ▸ h2

theorem isCoeffStable_mulIdeal_powIdeal (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hTaylorPreservesMonomial : TaylorMapPreservesMonomialDivisors k) (hMonomialsMemMono : MonomialsMemMono k)
    {Xs V : BirationalSpace k K} {π₀ J J' : IdealSheaf k K} (hX : IsNormalSeparatedVariety Xs) (hπ₀ : IsCoherentIdeal Xs π₀) (hVv : IsNormalSeparatedVariety V)
    (hVX : LiesOver V Xs) (hJ : IsCoherentIdeal V J) (hV1 : IsNormalSeparatedVariety (normalizedBlowup V J))
    (hJ'm : ∀ R ∈ normalizedBlowup V J, IsMonomialIdeal (pullback Xs π₀) J' R)
    {R : Subalgebra k K} (hR : R ∈ V) (hRpt : IsPoint R) (lc : LogCoordinates R (pullback Xs π₀ R))
    {σ : Type} [Finite σ] (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (v : Fin lc.r → σ) (he : ∀ i, τ (lc.e i) = C (lc.e i : K) * (1 + C 1 * X (v i)))
    {T : Set K} (hT : ∀ t ∈ T, ∃ a, t = laurentMonomial lc.e a) (hJRT : J R = spanIn R T)
    (d₀ : ℕ) {R' : Subalgebra k K} (hR' : R' ∈ normalizedBlowup V J) (hRR' : R ≤ R')
    (hτR' : ∀ x ∈ R', HasCoeffsIn (R' : Set K) (τ x)) :
    IsCoeffStable τ (mulIdeal (powIdeal (pullback V J) d₀) J' R') := by
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := id hR'
  have hR'pt : IsPoint R' := by obtain ⟨A, hA, h, -⟩ := hV.pt hV1 hR'; exact ⟨A, hA, h⟩
  have hR'l : IsLocalSubalgebra R' := (hB.pt hR'pt).1
  have hRR₀ : R ≤ R₀ := le_of_le_of_dominates hB hV hVv hR hR₀ hRR' hR'l hd
  have hpull : pullback V J R' = spanIn R' T := by
    rw [hI.pull_at hVv hR₀ hR'l hd, hI.gen hVv hJ hR hR₀ hRR₀, hJRT, spanIn_spanIn_of_le hRR₀,
      spanIn_spanIn_of_le hd.1]
  have hPs : IsCoeffStable τ (spanIn R' T) := by
    refine isCoeffStable_spanIn hτR' fun t ht => ?_
    obtain ⟨a, rfl⟩ := hT t ht
    exact fun n => spanIn_mono (Set.singleton_subset_iff.mpr ht)
      (hasCoeffsIn_spanIn_of_hasIntegralUnitSeries (hasIntegralUnitSeries_laurentMonomial lc.e v he a) R' n)
  have hpow : IsCoeffStable τ (powIdeal (pullback V J) d₀ R') := by
    show IsCoeffStable τ (((Submodule.span R' (pullback V J R')) ^ d₀ : Submodule R' K) : Set K)
    refine isCoeffStable_pow hτR' _ ?_ d₀
    show IsCoeffStable τ (spanIn R' (pullback V J R'))
    rw [hpull, spanIn_spanIn_of_le le_rfl]; exact hPs
  have hπR : pullback Xs π₀ R ⊆ R := pullback_subset hV hI hX hπ₀
  obtain ⟨b₀, hb₀Q, -, hrad⟩ := lc.bdry
  have hgR : laurentMonomial lc.e b₀ ∈ R := ((hMonomialsMemMono K (pullback Xs π₀) R hRpt hπR lc b₀ hb₀Q).1).1
  have hgrad : laurentMonomial lc.e b₀ ∈ radicalIn R (pullback Xs π₀ R) := by
    rw [hrad]
    exact ⟨hgR, 1, by rw [pow_one]; exact subset_spanIn _ rfl⟩
  obtain ⟨n, hn⟩ := hgrad.2
  have hn' : laurentMonomial lc.e b₀ ^ n ∈ pullback Xs π₀ R' := spanIn_pullback_subset_of_dominates hB hV hI hX hπ₀ hVX hRR' hR'l hR₀ hd hn
  have hJ' : IsCoeffStable τ (J' R') := by
    rw [hJ'm R' hR']
    refine isCoeffStable_spanIn hτR' fun m hm => ?_
    have hm' := hm.2
    obtain ⟨n', hn''⟩ := (hm'.2.2 hn').2
    have key := hTaylorPreservesMonomial K R' hR'pt τ (laurentMonomial lc.e b₀) m h0 hτR' (hRR' hgR) (MonomialNonUnits.laurentMonomial_ne_zero _ _)
      (hasCoeffsIn_spanIn_of_hasIntegralUnitSeries (hasIntegralUnitSeries_laurentMonomial lc.e v he b₀) R') hm'.1 hm'.2.1
      ⟨hRR' hgR, n * n', by rw [pow_mul]; exact hn''⟩
    exact fun d => spanIn_mono (Set.singleton_subset_iff.mpr hm) (key d)
  exact isCoeffStable_spanIn_mul hτR' hpow hJ'

end IntegralUnitSeries
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

end CoeffStableProductIdeals

section LogBlowupTransitivity

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
namespace IntegralUnitSeries
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset_spanIn_of_subset {R : Subalgebra k K} {X Y : Set K} (h : X ⊆ spanIn R Y) : spanIn R X ⊆ spanIn R Y := by
  intro x hx
  have h1 := spanIn_mono (R := R) h hx
  rwa [spanIn_spanIn_of_le (le_refl R) Y] at h1

theorem isMonomialIdeal_extendFromOpen (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hGC : LogChartOnBasicOpen k)
    (hLogChartTaylorExistsUnique : LogChartTaylorMapExistsUnique k) (hCS : LogChartSaturatedBaseChange k) (hML : TaylorStableIdealMonomial k) (hMonomialDivisorUnitMul : MonomialDivisorEqUnitMulMonomial k) (hTaylorPreservesMonomialDiv : TaylorMapPreservesMonomialDivisors k)
    (hMonomialsMemMono : MonomialsMemMono k) {Xs V : BirationalSpace k K} {π₀ J J' : IdealSheaf k K} (hX : IsNormalSeparatedVariety Xs) (hπ₀ : IsCoherentIdeal Xs π₀)
    (hVv : IsNormalSeparatedVariety V) (hVX : LiesOver V Xs) (hgood : ∀ R ∈ V, IsLogRegular (pullback Xs π₀) R)
    (hJ : IsCoherentIdeal V J) (hJm : ∀ R ∈ V, IsMonomialIdeal (pullback Xs π₀) J R) (hV1 : IsNormalSeparatedVariety (normalizedBlowup V J))
    (hJ'm : ∀ R ∈ normalizedBlowup V J, IsMonomialIdeal (pullback Xs π₀) J' R) (d₀ : ℕ) {R : Subalgebra k K} (hR : R ∈ V) :
    IsMonomialIdeal (pullback Xs π₀) (extendFromOpen (normalizedBlowup V J) (mulIdeal (powIdeal (pullback V J) d₀) J')) R := by
  classical
  obtain ⟨A₁, hA₁, hRA₁, hA₁V⟩ := hV.pt hVv hR
  have hRpt : IsPoint R := ⟨A₁, hA₁, hRA₁⟩
  obtain ⟨-, -, -, hRnoeth, -⟩ := hB.pt hRpt
  let lc : LogCoordinates R (pullback Xs π₀ R) := (hgood R hR).some
  have hπV : IsCoherentIdeal V (pullback Xs π₀) := (hI.pull_idl hX (isOpenIn_self hV hVv) hVX hπ₀).1
  have hπR : pullback Xs π₀ R ⊆ R := pullback_subset hV hI hX hπ₀
  obtain ⟨S, hSf, hSA, -, hSR⟩ := hπV A₁ hA₁ hA₁V
  obtain ⟨s₀, hs₀A, hs₀u, a₀, hLC⟩ := hGC K (pullback Xs π₀) A₁ R hA₁ hRA₁ ⟨S, hSf, hSA, hSR⟩ lc
  have hRA' : R ∈ spec (localizationAway A₁ s₀) := by
    rw [(hB.away_chart hA₁ hs₀A hs₀u.2.1).2]; exact ⟨hRA₁, hs₀u⟩
  have hRloc : IsLocalizationOf (localizationAway A₁ s₀) R := (hB.spec_iff.mp hRA').2
  obtain ⟨τ, hτ, hτA⟩ := (hLogChartTaylorExistsUnique K (pullback Xs π₀) (localizationAway A₁ s₀) lc.r lc.c lc.d lc.e lc.Q lc.y lc.W a₀ hLC).1 1
  have hτA' := hτA (localizationAway A₁ s₀).one_mem
  have hτR : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) :=
    hasCoeffsIn_of_isLocalizationOf hRloc (fun p hp n => hRloc.1 (hτA' p hp n)) hτ.1
  have hJR := hJm R hR
  obtain ⟨hJRR, hJRspan, -⟩ := hI.at_pt (isOpenIn_self hV hVv) hJ hR
  let Se : Set K := {x | x ∈ J R ∧ ∃ a ∈ lc.Q, x = laurentMonomial lc.e a}
  have hSe : J R = spanIn R Se := by
    apply le_antisymm (α := Set K)
    · intro x hx
      rw [hJR] at hx
      refine spanIn_subset_spanIn_of_subset (fun m hm => ?_) hx
      obtain ⟨a, haQ, hu⟩ := hMonomialDivisorUnitMul K (pullback Xs π₀) R hRpt lc m hm.2
      have hm0 : m ≠ 0 := hm.2.2.1
      have hea : laurentMonomial lc.e a ∈ J R := by
        have e1 : laurentMonomial lc.e a = (m / laurentMonomial lc.e a)⁻¹ * m := by
          rw [inv_div, div_mul_cancel₀ _ hm0]
        rw [e1, ← hJRspan]
        have : (m / laurentMonomial lc.e a)⁻¹ * m = (⟨_, hu.2.2⟩ : R) • m := by rw [Subalgebra.smul_def, smul_eq_mul]
        rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span hm.1)
      have e2 : m = (⟨_, hu.1⟩ : R) • laurentMonomial lc.e a := by
        rw [Subalgebra.smul_def, smul_eq_mul, div_mul_cancel₀ _ (MonomialNonUnits.laurentMonomial_ne_zero _ _)]
      rw [e2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨hea, a, haQ, rfl⟩)
    · rw [← hJRspan]; exact spanIn_mono fun x hx => hx.1
  obtain ⟨T, hTSe, hTf, hTspan⟩ := hB.fin_span (A := R) (S := Se) hRnoeth (fun x hx => hJRR hx.1)
  have hJRT : J R = spanIn R T := by rw [hSe]; exact hTspan.symm
  let ex : K → (Fin lc.r → ℤ) := fun t => if h : ∃ a ∈ lc.Q, t = laurentMonomial lc.e a then h.choose else 0
  have hex : ∀ t ∈ T, ex t ∈ lc.Q ∧ t = laurentMonomial lc.e (ex t) := by
    intro t ht
    have h : ∃ a ∈ lc.Q, t = laurentMonomial lc.e a := (hTSe ht).2
    simp only [ex, dif_pos h]; exact h.choose_spec
  have hτR' : ∀ R' ∈ normalizedBlowup V J, R ≤ R' → ∀ x ∈ R', HasCoeffsIn (R' : Set K) (τ x) := by
    intro R' hR' hRR'
    obtain ⟨s, hs, -, hsR'⟩ := (hN.at_pt hVv hJ hR hJRT).mp ⟨hR', hRR'⟩
    exact hasCoeffsIn_of_mem_spec_normalizedBlowupChart hB hCS hLC hRA' τ hτ hτA' hTf ex hex hs hsR'
  let I := extendFromOpen (normalizedBlowup V J) (mulIdeal (powIdeal (pullback V J) d₀) J') R
  have hstab : ∀ f ∈ I, HasCoeffsIn I (τ f) := by
    intro f hf n
    refine ⟨hτR f hf.1 n, fun R' hR' hRR' => ?_⟩
    exact isCoeffStable_mulIdeal_powIdeal hB hV hI hTaylorPreservesMonomialDiv hMonomialsMemMono hX hπ₀ hVv hVX hJ hV1 hJ'm hR hRpt lc τ hτ.1 (fun i => Sum.inl i) hτ.2.1
      (fun t ht => ⟨ex t, (hex t ht).2⟩) hJRT d₀ hR' hRR' (hτR' R' hR' hRR') f (hf.2 R' hR' hRR') n
  have hIdealSubsetRing : I ⊆ R := fun f hf => hf.1
  have hIspan : spanIn R I = I := by
    apply le_antisymm (α := Set K) _ (subset_spanIn I)
    intro x hx
    have hx' : x ∈ Submodule.span R I := hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy => exact hy
    | zero => exact ⟨R.zero_mem, fun R' _ _ => Submodule.zero_mem _⟩
    | add y z _ _ hy hz =>
      exact ⟨R.add_mem hy.1 hz.1, fun R' h1 h2 => Submodule.add_mem _ (hy.2 R' h1 h2) (hz.2 R' h1 h2)⟩
    | smul r y _ hy =>
      refine ⟨?_, fun R' h1 h2 => ?_⟩
      · rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 hy.1
      · have : (r • y : K) = (⟨(r : K), h2 r.2⟩ : R') • y := by
          rw [Subalgebra.smul_def, Subalgebra.smul_def]
        rw [this]; exact Submodule.smul_mem _ _ (hy.2 R' h1 h2)
  have hML' := hML K (pullback Xs π₀) R hRpt lc τ I hτ.1
    (show IsLogTaylorTranslation lc 1 τ from ⟨hτ.2.1, hτ.2.2.1, hτ.2.2.2⟩) hIdealSubsetRing hIspan hstab
  show I = spanIn R (I ∩ monomials (pullback Xs π₀) R)
  apply le_antisymm (α := Set K)
  · intro x hx
    rw [hML'] at hx
    refine spanIn_mono (Y := I ∩ monomials (pullback Xs π₀) R) (fun m hm => ⟨hm.1, ?_⟩) hx
    obtain ⟨a, ha, rfl⟩ := hm.2
    exact (hMonomialsMemMono K (pullback Xs π₀) R hRpt hπR lc a ha).1
  · intro x hx
    rw [← hIspan]; exact spanIn_mono (fun m hm => hm.1) hx

end IntegralUnitSeries

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.IntegralUnitSeries in
theorem logBlowupTransitive (k : Type*) [Field k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k)
    (hCG : ClosureExtensionOfIdeal k) (hBC : NormalizedBlowupCompEqBlowupMul k) (hGC : LogChartOnBasicOpen k) (hLogChartTaylorExistsUnique : LogChartTaylorMapExistsUnique k) (hCS : LogChartSaturatedBaseChange k)
    (hML : TaylorStableIdealMonomial k) (hMonomialDivisorUnitMul : MonomialDivisorEqUnitMulMonomial k) (hTaylorPreservesMonomialDiv : TaylorMapPreservesMonomialDivisors k) (hMonomialsMemMono : MonomialsMemMono k) : LogBlowupTransitive k := by
  intro K _ _ Xs π₀ V V₁ V₂ hGS h1 h2
  obtain ⟨hX, hπ₀, hVv, hVX, hgood⟩ := hGS
  obtain ⟨J, hJ, hJm, rfl⟩ := h1
  obtain ⟨J', hJ', hJ'm, rfl⟩ := h2
  obtain ⟨hV1, hV1mod, -, -⟩ := hN.var hVv hJ
  obtain ⟨d₀, hd⟩ := hBC hVv hJ hJ'
  have hnbl := (hd d₀ le_rfl).2
  have hpJ : IsCoherentIdeal (normalizedBlowup V J) (pullback V J) := (hI.pull_idl hVv (isOpenIn_self hV hV1) hV1mod.1 hJ).1
  have hI₁ : IsCoherentIdeal (normalizedBlowup V J) (mulIdeal (powIdeal (pullback V J) d₀) J') :=
    (hI.ops ((hI.ops hpJ hpJ).2.2.1 d₀) hJ').1
  exact ⟨extendFromOpen (normalizedBlowup V J) (mulIdeal (powIdeal (pullback V J) d₀) J'), (hCG hVv hV1 hI₁).1,
    fun R hR => isMonomialIdeal_extendFromOpen hB hV hI hN hGC hLogChartTaylorExistsUnique hCS hML hMonomialDivisorUnitMul hTaylorPreservesMonomialDiv hMonomialsMemMono hX hπ₀ hVv hVX hgood hJ hJm hV1 hJ'm d₀ hR,
    hnbl.symm⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

end LogBlowupTransitivity
