module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.CodimensionBoundsAndStableIdeals
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResidueCoordinates
public import Mathlib.RingTheory.Ideal.Cotangent
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormAndCarriers
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResiduePBasisLift

@[expose] public section

section CotangentSpaceGenerators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsHomogeneousLogCoord
open IsLocalRing Module

theorem span_eq_maximalIdeal_iff_span_cotangent_eq_top {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (S : Set R)
    (hS : S ⊆ maximalIdeal R) : Ideal.span S = maximalIdeal R ↔
      Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' {z : maximalIdeal R | (z : R) ∈ S}) = ⊤ := by
  rw [CotangentSpace.span_image_eq_top_iff]
  have himg : ((maximalIdeal R).subtype '' {z : maximalIdeal R | (z : R) ∈ S}) = S := by
    ext x; constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hx; exact ⟨⟨x, hS hx⟩, hx, rfl⟩
  constructor
  · intro h
    apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
    rw [Submodule.map_span, himg, Submodule.map_top, Submodule.range_subtype]
    exact h
  · intro h
    have := congrArg (Submodule.map (maximalIdeal R).subtype) h
    rw [Submodule.map_span, himg, Submodule.map_top, Submodule.range_subtype] at this
    exact this

theorem exists_span_union_eq_maximalIdeal_of_mem_generators {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M H : Set R) {c : ℕ} (y : Fin c → R) (hM : M ⊆ maximalIdeal R) (hH : H ⊆ maximalIdeal R)
    (hy : ∀ i, y i ∈ maximalIdeal R)
    (h1 : Ideal.span (M ∪ Set.range y) = maximalIdeal R) (h2 : Ideal.span H = maximalIdeal R) :
    ∃ y' : Fin c → R, (∀ i, y' i ∈ H ∨ y' i = 0) ∧ Ideal.span (M ∪ Set.range y') = maximalIdeal R := by
  classical
  set m := maximalIdeal R with hm
  set κ := ResidueField R
  set φ := m.toCotangent
  set Mz : Set m := {z : m | (z : R) ∈ M}
  set W : Submodule κ (CotangentSpace R) := Submodule.span κ (φ '' Mz)
  set yz : Fin c → m := fun i => ⟨y i, hy i⟩
  have hyM : M ∪ Set.range y ⊆ m := Set.union_subset hM (Set.range_subset_iff.2 hy)
  have hV := (span_eq_maximalIdeal_iff_span_cotangent_eq_top _ hyM).1 h1
  have hset : {z : m | (z : R) ∈ M ∪ Set.range y} = Mz ∪ Set.range yz := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_range, Mz, yz]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, Subtype.ext hi⟩
    · rintro (h | ⟨i, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, rfl⟩
  rw [hset, Set.image_union, Submodule.span_union, ← Set.range_comp] at hV
  set b : Fin c → CotangentSpace R ⧸ W := fun i => W.mkQ (φ (yz i))
  have hb : Submodule.span κ (Set.range b) = ⊤ := by
    have := (Submodule.map_mkQ_eq_top (p := W) (p' := Submodule.span κ (Set.range (φ ∘ yz)))).2 hV
    rw [Submodule.map_span, ← Set.range_comp] at this
    exact this
  have hfin : Module.Finite κ (CotangentSpace R ⧸ W) := by
    have : Module.Finite κ (Submodule.span κ (Set.range b)) := Module.Finite.span_of_finite κ (Set.finite_range b)
    rw [hb] at this
    exact Module.Finite.equiv (LinearEquiv.ofTop (⊤ : Submodule κ _) rfl)
  have hrank : finrank κ (CotangentSpace R ⧸ W) ≤ c := by
    have := finrank_range_le_card (R := κ) b
    rw [Set.finrank, hb, finrank_top] at this
    simpa using this
  set Hz : Set m := {z : m | (z : R) ∈ H}
  have hVH := (span_eq_maximalIdeal_iff_span_cotangent_eq_top _ hH).1 h2
  set t : Set (CotangentSpace R ⧸ W) := W.mkQ '' (φ '' Hz)
  have ht : Submodule.span κ t = ⊤ := by
    have h3 : W ⊔ Submodule.span κ (φ '' Hz) = ⊤ := by rw [hVH]; exact sup_top_eq _
    have := (Submodule.map_mkQ_eq_top (p := W) (p' := Submodule.span κ (φ '' Hz))).2 h3
    rw [Submodule.map_span] at this
    exact this
  obtain ⟨bs, hbst, hbsspan, hli⟩ := exists_linearIndependent κ t
  have hbsfin : bs.Finite := hli.set_finite_of_isNoetherian
  lift bs to Finset (CotangentSpace R ⧸ W) using hbsfin
  have hcard : bs.card ≤ c := (hli.finset_card_le_finrank).trans hrank
  have hch : ∀ z ∈ bs, ∃ h : m, (h : R) ∈ H ∧ W.mkQ (φ h) = z := by
    intro z hz
    obtain ⟨w, ⟨h, hh, rfl⟩, rfl⟩ := hbst hz
    exact ⟨h, hh, rfl⟩
  choose! g hgH hgz using hch
  set n := bs.card
  set e := bs.equivFin
  set y' : Fin c → R := fun i => if hi : (i : ℕ) < n then ((g (e.symm ⟨i, hi⟩ : CotangentSpace R ⧸ W)) : R) else 0
  have hy'H : ∀ i, y' i ∈ H ∨ y' i = 0 := by
    intro i
    by_cases hi : (i : ℕ) < n
    · left; simp only [y', dif_pos hi]; exact hgH _ (e.symm ⟨i, hi⟩).2
    · right; simp only [y', dif_neg hi]
  refine ⟨y', hy'H, ?_⟩
  have hy'm : M ∪ Set.range y' ⊆ m := by
    refine Set.union_subset hM (Set.range_subset_iff.2 fun i => ?_)
    rcases hy'H i with h | h
    · exact hH h
    · rw [h]; exact m.zero_mem
  rw [span_eq_maximalIdeal_iff_span_cotangent_eq_top _ hy'm]
  set S := Submodule.span κ (φ '' {z : m | (z : R) ∈ M ∪ Set.range y'})
  have hWS : W ≤ S := Submodule.span_mono (Set.image_mono fun z hz => Or.inl hz)
  have hbS : (bs : Set (CotangentSpace R ⧸ W)) ⊆ Submodule.map W.mkQ S := by
    intro z hz
    have hi : ((e ⟨z, hz⟩ : Fin n) : ℕ) < c := lt_of_lt_of_le (e ⟨z, hz⟩).2 hcard
    refine ⟨φ (g z), Submodule.subset_span ⟨g z, Or.inr ⟨⟨_, hi⟩, ?_⟩, rfl⟩, hgz z hz⟩
    simp only [y', Fin.eta, Equiv.symm_apply_apply]
    rw [dif_pos (e ⟨z, hz⟩).2]
  have hmap : Submodule.map W.mkQ S = ⊤ := by
    rw [eq_top_iff, ← ht, ← hbsspan]
    exact Submodule.span_le.2 hbS
  have := (Submodule.map_mkQ_eq_top (p := W) (p' := S)).1 hmap
  rwa [sup_eq_right.2 hWS] at this

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsHomogeneousLogCoord

end CotangentSpaceGenerators

section NonUnitGenerators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsHomogeneousLogCoord
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations IsLocalRing
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem image_coe_preimage_eq (R : Subalgebra k K) (S : Set K) (hS : S ⊆ R) :
    ((↑) : R → K) '' {x : R | (x : K) ∈ S} = S := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hx
    exact ⟨⟨x, hS hx⟩, hx, rfl⟩

theorem exists_nonUnitsIn_eq_spanIn_union_of_mem (R : Subalgebra k K) [IsLocalRing R] [IsNoetherianRing R] (Mk Hk : Set K) {c : ℕ}
    (y : Fin c → K) (hM : Mk ⊆ nonUnitsIn R) (hH : Hk ⊆ nonUnitsIn R) (hy : ∀ i, y i ∈ nonUnitsIn R)
    (h1 : nonUnitsIn R = spanIn R (Mk ∪ Set.range y)) (h2 : nonUnitsIn R = spanIn R Hk) :
    ∃ y' : Fin c → K, (∀ i, y' i ∈ Hk ∨ y' i = 0) ∧ nonUnitsIn R = spanIn R (Mk ∪ Set.range y') := by
  have hsub : nonUnitsIn R ⊆ (R : Set K) := fun x hx => hx.1
  set MR : Set R := {x | (x : K) ∈ Mk}
  set HR : Set R := {x | (x : K) ∈ Hk}
  set yR : Fin c → R := fun i => ⟨y i, (hy i).1⟩
  have hMR : MR ⊆ maximalIdeal R := fun x hx => (coe_mem_nonUnitsIn_iff R x).1 (hM hx)
  have hHR : HR ⊆ maximalIdeal R := fun x hx => (coe_mem_nonUnitsIn_iff R x).1 (hH hx)
  have hyR : ∀ i, yR i ∈ maximalIdeal R := fun i => (coe_mem_nonUnitsIn_iff R (yR i)).1 (hy i)
  have himM : ((↑) : R → K) '' MR = Mk := image_coe_preimage_eq R Mk (hM.trans hsub)
  have himH : ((↑) : R → K) '' HR = Hk := image_coe_preimage_eq R Hk (hH.trans hsub)
  have inj : Function.Injective (Set.image ((↑) : R → K)) :=
    Set.image_injective.2 Subtype.coe_injective
  have e1 : Ideal.span (MR ∪ Set.range yR) = maximalIdeal R := by
    apply SetLike.coe_injective
    apply inj
    rw [← spanIn_image_eq_image_span, Set.image_union, himM, ← Set.range_comp, ← nonUnitsIn_eq_image_maximalIdeal]
    exact h1.symm
  have e2 : Ideal.span HR = maximalIdeal R := by
    apply SetLike.coe_injective
    apply inj
    rw [← spanIn_image_eq_image_span, himH, ← nonUnitsIn_eq_image_maximalIdeal]
    exact h2.symm
  obtain ⟨y'R, hy'H, hy'span⟩ := exists_span_union_eq_maximalIdeal_of_mem_generators MR HR yR hMR hHR hyR e1 e2
  refine ⟨fun i => (y'R i : K), fun i => ?_, ?_⟩
  · rcases hy'H i with h | h
    · exact Or.inl h
    · right
      show ((y'R i : R) : K) = 0
      rw [h]
      rfl
  · rw [nonUnitsIn_eq_image_maximalIdeal, ← hy'span, ← spanIn_image_eq_image_span, Set.image_union, himM, ← Set.range_comp]
    rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsHomogeneousLogCoord

end NonUnitGenerators

section HomogeneousBaseUnits

section LaurentMonomials

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsHomogeneousLogCoord
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem isUnitIn_zpow {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) (n : ℤ) : IsUnitIn R (x ^ n) := by
  have hp : ∀ m : ℕ, IsUnitIn R (x ^ m) := fun m => by
    induction m with
    | zero => simpa using isUnitIn_one R
    | succ m ih => rw [pow_succ]; exact isUnitIn_mul ih hx
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using hp m
  · rw [zpow_neg, zpow_natCast]; exact isUnitIn_inv (hp m)

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitIn R (f i)) :
    IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isUnitIn_one R
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mul_mem_spanIn {R : Subalgebra k K} {A : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ spanIn R A) :
    r * x ∈ spanIn R A := by
  have := Submodule.smul_mem (Submodule.span R A) (⟨r, hr⟩ : R) (show x ∈ Submodule.span R A from hx)
  show r * x ∈ Submodule.span R A
  simpa [Subalgebra.smul_def] using this

theorem spanIn_subset_spanIn_of_subset {R : Subalgebra k K} {A B : Set K} (h : A ⊆ spanIn R B) : spanIn R A ⊆ spanIn R B :=
  fun _ hx => Submodule.span_le.2 h hx

theorem subset_spanIn (R : Subalgebra k K) (A : Set K) : A ⊆ spanIn R A := Submodule.subset_span

theorem spanIn_subset_of_subset {R : Subalgebra k K} {A : Set K} (hA : A ⊆ R) : spanIn R A ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R A at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hA hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hy

theorem spanIn_subset_spanIn_of_le {A R : Subalgebra k K} (h : A ≤ R) (X : Set K) : spanIn A X ⊆ spanIn R X := by
  intro x hx
  change x ∈ Submodule.span A X at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact subset_spanIn R X hy
  | zero => exact (Submodule.span R X).zero_mem
  | add y z _ _ hy hz => exact (Submodule.span R X).add_mem hy hz
  | smul r y _ hy => rw [Subalgebra.smul_def]; exact mul_mem_spanIn (h r.2) hy

theorem spanIn_eq_of_subset_of_subset {R : Subalgebra k K} {A B : Set K} (h1 : A ⊆ spanIn R B) (h2 : B ⊆ spanIn R A) :
    spanIn R A = spanIn R B :=
  Set.Subset.antisymm (spanIn_subset_spanIn_of_subset h1) (spanIn_subset_spanIn_of_subset h2)

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : LogCharts.laurentMonomial e (a + b) = LogCharts.laurentMonomial e a * LogCharts.laurentMonomial e b := by
  simp only [LogCharts.laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : LogCharts.laurentMonomial e 0 = 1 := by simp [LogCharts.laurentMonomial]

theorem laurentMonomial_neg {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : LogCharts.laurentMonomial e (-a) = (LogCharts.laurentMonomial e a)⁻¹ := by
  simp only [LogCharts.laurentMonomial, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, Units.val_inv_eq_inv_val]

theorem laurentMonomial_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : LogCharts.laurentMonomial e (Pi.single i 1) = e i := by
  classical
  unfold LogCharts.laurentMonomial
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : LogCharts.laurentMonomial e a ≠ 0 := by
  unfold LogCharts.laurentMonomial; exact Units.ne_zero _

theorem laurentMonomial_div {r : ℕ} (e e' : Fin r → Kˣ) (a : Fin r → ℤ) :
    LogCharts.laurentMonomial e a / LogCharts.laurentMonomial e' a = ∏ i, ((e i : K) / (e' i : K)) ^ a i := by
  simp only [LogCharts.laurentMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val, div_zpow, Finset.prod_div_distrib]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsHomogeneousLogCoord

end LaurentMonomials

section HomogeneousBaseUnits

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsHomogeneousLogCoord
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras MvPowerSeries
universe u
variable {k : Type u} [Field k]

theorem exists_isHomogeneous_div_isUnitIn_of_mem_monomials (hB : SubalgebraSpecProperties k) (hT : TorusPresentationProperties k) (hK : PreservationProperties k)
    {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j) (π : IdealSheaf k K)
    (A R : Subalgebra k K) (S : Set K) (hA : GlobalPresentations.IsAffineChart A) (hGA : G.IsGradedSubalgebra A) (hR : R ∈ spec A)
    (hSA : S ⊆ A) (hShom : ∀ f ∈ S, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f) (hS0 : ∃ f ∈ S, f ≠ 0) (hπ : π R = spanIn R S)
    {m : K} (hm : m ∈ monomials π R) : ∃ t, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G t ∧ t ≠ 0 ∧ IsUnitIn R (m / t) := by
  obtain ⟨p, hp⟩ := hT.ex G
  have hmove : IsConstantCoeffSection (p.τ : K → MvPowerSeries (Fin p.N) K) := p.id0
  obtain ⟨hlocR, hloc⟩ := hB.spec_iff.1 hR
  have hAR : A ≤ R := hloc.1
  have hkR : Preserves p.τ R := hT.keeps hp hGA hloc
  have hlocA : IsLocalizationOf A A := ⟨le_rfl, fun x hx => ⟨x, hx, 1, A.one_mem, isUnitIn_one A, by simp⟩⟩
  have hkA : Preserves p.τ A := hT.keeps hp hGA hlocA
  have hpt : IsPoint R := ⟨A, hA, hR⟩
  have hSR : S ⊆ R := fun x hx => hAR (hSA hx)
  have hπR : π R ⊆ R := by rw [hπ]; exact spanIn_subset_of_subset hSR
  have hπ0 : ∃ f ∈ π R, f ≠ 0 := by
    obtain ⟨f, hf, hf0⟩ := hS0; exact ⟨f, by rw [hπ]; exact subset_spanIn R S hf, hf0⟩
  have hcS : ∀ f ∈ S, HasCoeffsIn (spanIn R S) (p.τ f) := by
    intro f hf d
    obtain ⟨u, hu, -, hτ⟩ := hT.scales hp f (hShom f hf)
    rw [hτ, MvPowerSeries.coeff_C_mul, mul_comm]
    exact mul_mem_spanIn (mem_of_mem_primeSubfield_bot R (hu d)) (subset_spanIn R S hf)
  have hcπ : ∀ f ∈ π R, HasCoeffsIn (radicalIn R (π R)) (p.τ f) := by
    intro f hf d
    rw [hπ] at hf ⊢
    have h := hK.kspan p.τ hkR hcS f hf d
    exact ⟨spanIn_subset_of_subset hSR h, 1, by rw [pow_one]; exact subset_spanIn R _ h⟩
  have hsc : IsUnitMultiple R p.τ m := hK.kmono p.τ hmove hpt hkR hπR hπ0 hcπ hm.1 hm.2.1 hm.2.2
  obtain ⟨u, hu, -, hτm⟩ := hsc
  set I : Set K := {x | x ∈ A ∧ x ∈ spanIn R {m}} with hIdef
  have hIA : I ⊆ A := fun x hx => hx.1
  have hIspan : spanIn A I = I := by
    refine Set.Subset.antisymm ?_ (subset_spanIn A I)
    intro x hx
    change x ∈ Submodule.span A I at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact hy
    | zero => exact ⟨A.zero_mem, (Submodule.span R {m}).zero_mem⟩
    | add y z _ _ hy hz => exact ⟨A.add_mem hy.1 hz.1, (Submodule.span R {m}).add_mem hy.2 hz.2⟩
    | smul r y _ hy => rw [Subalgebra.smul_def]; exact ⟨A.mul_mem r.2 hy.1, mul_mem_spanIn (hAR r.2) hy.2⟩
  have hcm : ∀ f ∈ ({m} : Set K), HasCoeffsIn (spanIn R {m}) (p.τ f) := by
    intro f hf d
    rw [Set.mem_singleton_iff.1 hf, hτm, MvPowerSeries.coeff_C_mul, mul_comm]
    exact mul_mem_spanIn (hu d) (subset_spanIn R _ (Set.mem_singleton m))
  have hkI : Preserves p.τ I := by
    intro f hf d
    exact ⟨hkA f hf.1 d, hK.kspan p.τ hkR hcm f hf.2 d⟩
  have hIhom := hT.hom_of_keeps hp hGA hIA hIspan hkI
  have hm0 : m ≠ 0 := hm.2.1
  have hmI : m ∈ spanIn R I := by
    obtain ⟨a, ha, b, hb, hbu, hab⟩ := hloc.2 m hm.1
    have hbm : b * m = a := by rw [hab, mul_div_cancel₀ _ hbu.2.1]
    have haI : a ∈ I := ⟨ha, by rw [← hbm]; exact mul_mem_spanIn (hAR hb) (subset_spanIn R _ (Set.mem_singleton m))⟩
    have : m = b⁻¹ * a := by rw [← hbm, inv_mul_cancel_left₀ hbu.2.1]
    rw [this]; exact mul_mem_spanIn hbu.2.2 (subset_spanIn R I haI)
  have hIH : I ⊆ spanIn R {f | f ∈ I ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f} := by
    intro x hx
    have hx' : x ∈ spanIn A {f | f ∈ I ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f} := by rw [← hIhom]; exact hx
    exact spanIn_subset_spanIn_of_le hAR _ hx'
  have hspan : spanIn R {f | f ∈ I ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f} = spanIn R {m} := by
    apply Set.Subset.antisymm
    · exact spanIn_subset_spanIn_of_subset (fun x hx => hx.1.2)
    · apply spanIn_subset_spanIn_of_subset
      intro x hx; rw [Set.mem_singleton_iff.1 hx]
      exact spanIn_subset_spanIn_of_subset hIH hmI
  obtain ⟨t, htH, ht0, hst⟩ := hB.gen_of_princ hlocR hm0 hspan
  have hmt : spanIn R {m} = spanIn R {t} := hspan.symm.trans hst
  have hm1 : m ∈ spanIn R {t} := by rw [← hmt]; exact subset_spanIn R _ (Set.mem_singleton m)
  have ht1 : t ∈ spanIn R {m} := by rw [hmt]; exact subset_spanIn R _ (Set.mem_singleton t)
  obtain ⟨r, hr, hmr⟩ := (mem_spanIn_singleton R t m).1 hm1
  obtain ⟨s, hs, hts⟩ := (mem_spanIn_singleton R m t).1 ht1
  refine ⟨t, htH.2, ht0, ?_⟩
  have hrm : m / t = r := by rw [hmr, mul_div_cancel_right₀ _ ht0]
  have hr0 : r ≠ 0 := by rintro rfl; rw [zero_mul] at hmr; exact hm0 hmr
  have hsr : s * r = 1 := by
    apply mul_right_cancel₀ ht0
    rw [one_mul, mul_assoc, ← hmr, ← hts]
  rw [hrm]
  refine ⟨hr, hr0, ?_⟩
  rw [show r⁻¹ = s from ((mul_eq_one_iff_eq_inv₀ hr0).1 hsr).symm]; exact hs

theorem exists_isHomogeneous_baseUnits_of_spanIn (hB : SubalgebraSpecProperties k) (hT : TorusPresentationProperties k) (hK : PreservationProperties k) (hMonomialsMemMono : LogCharts.MonomialsMemMono k)
    {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j) (π : IdealSheaf k K)
    (A R : Subalgebra k K) (S : Set K) (hA : GlobalPresentations.IsAffineChart A) (hGA : G.IsGradedSubalgebra A) (hR : R ∈ spec A)
    (hSA : S ⊆ A) (hShom : ∀ f ∈ S, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f) (hS0 : ∃ f ∈ S, f ≠ 0) (hπ : π R = spanIn R S)
    (c : LogCoordinates R (π R)) :
    ∃ e' : Fin c.r → Kˣ, (∀ i, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G (e' i : K)) ∧ ∀ a, IsUnitIn R (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial c.e a / Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial e' a) := by
  have hAR : A ≤ R := (hB.spec_iff.1 hR).2.1
  have hpt : IsPoint R := ⟨A, hA, hR⟩
  have hπR : π R ⊆ R := by rw [hπ]; exact spanIn_subset_of_subset fun x hx => hAR (hSA hx)
  have P : ∀ a, ∃ t, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G t ∧ t ≠ 0 ∧ IsUnitIn R (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial c.e a / t) := by
    intro a
    have ha : a ∈ AddSubgroup.closure (c.Q : Set (Fin c.r → ℤ)) := by rw [c.gen]; trivial
    induction ha using AddSubgroup.closure_induction with
    | mem x hx => exact exists_isHomogeneous_div_isUnitIn_of_mem_monomials hB hT hK G π A R S hA hGA hR hSA hShom hS0 hπ ((hMonomialsMemMono K π R hpt hπR c x hx).1)
    | zero => exact ⟨1, ⟨0, G.one⟩, one_ne_zero, by rw [laurentMonomial_zero, div_one]; exact isUnitIn_one R⟩
    | add x y _ _ hx hy =>
      obtain ⟨t, ⟨l, hl⟩, ht0, htu⟩ := hx
      obtain ⟨t', ⟨l', hl'⟩, ht0', htu'⟩ := hy
      refine ⟨t * t', ⟨l + l', G.mul l l' t t' hl hl'⟩, mul_ne_zero ht0 ht0', ?_⟩
      rw [laurentMonomial_add, mul_div_mul_comm]; exact isUnitIn_mul htu htu'
    | neg x _ hx =>
      obtain ⟨t, ⟨l, hl⟩, ht0, htu⟩ := hx
      refine ⟨t⁻¹, ⟨-l, G.inv l t hl⟩, inv_ne_zero ht0, ?_⟩
      rw [laurentMonomial_neg, inv_div_inv, ← inv_div]; exact isUnitIn_inv htu
  choose t ht hne hu using fun i : Fin c.r => P (Pi.single i 1)
  refine ⟨fun i => Units.mk0 (t i) (hne i), fun i => ht i, fun a => ?_⟩
  rw [laurentMonomial_div]
  refine isUnitIn_prod _ _ fun i _ => isUnitIn_zpow ?_ _
  have := hu i; rw [laurentMonomial_single] at this; exact this

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsHomogeneousLogCoord

end HomogeneousBaseUnits

end HomogeneousBaseUnits

open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsHomogeneousLogCoord

universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsHomogeneousLogCoord (hB : SubalgebraSpecProperties k) (hGr : GradedSubalgebraProperties k) (hT : TorusPresentationProperties k) (hK : PreservationProperties k) (hMonomialsMemMono : LogCharts.MonomialsMemMono k) :
    ExistsHomogeneousLogCoord k := by
  intro K _ _ j Gr π A R S hA hGA hR hmax hSA hShom hS0 hπ c
  obtain ⟨hlocR, hloc⟩ := hB.spec_iff.1 hR
  have hAR : A ≤ R := hloc.1
  have : IsLocalRing R := hB.loc_iff.1 hlocR
  have hpt : IsPoint R := ⟨A, hA, hR⟩
  have : IsNoetherianRing R := (hB.pt hpt).2.2.2.1
  obtain ⟨e', he'hom, he'u⟩ := exists_isHomogeneous_baseUnits_of_spanIn hB hT hK hMonomialsMemMono Gr π A R S hA hGA hR hSA hShom hS0 hπ c
  set Mk : Set K := {f | ∃ a ∈ c.Q, a ≠ 0 ∧ f = ((∏ i, c.e i ^ a i : Kˣ) : K)}
  set Mk' : Set K := {f | ∃ a ∈ c.Q, a ≠ 0 ∧ f = ((∏ i, e' i ^ a i : Kˣ) : K)}
  have htr : ∀ Y : Set K, spanIn R (Mk ∪ Y) = spanIn R (Mk' ∪ Y) := by
    intro Y
    apply spanIn_eq_of_subset_of_subset
    · rintro f (⟨a, ha, ha0, rfl⟩ | hf)
      · have hmem : LogCharts.laurentMonomial e' a ∈ spanIn R (Mk' ∪ Y) :=
          subset_spanIn R _ (Or.inl ⟨a, ha, ha0, rfl⟩)
        have := mul_mem_spanIn (he'u a).1 hmem
        rwa [div_mul_cancel₀ _ (laurentMonomial_ne_zero e' a)] at this
      · exact subset_spanIn R _ (Or.inr hf)
    · rintro f (⟨a, ha, ha0, rfl⟩ | hf)
      · have hmem : LogCharts.laurentMonomial c.e a ∈ spanIn R (Mk ∪ Y) :=
          subset_spanIn R _ (Or.inl ⟨a, ha, ha0, rfl⟩)
        have := mul_mem_spanIn (isUnitIn_inv (he'u a)).1 hmem
        rwa [inv_div, div_mul_cancel₀ _ (laurentMonomial_ne_zero c.e a)] at this
      · exact subset_spanIn R _ (Or.inr hf)
  have hmaxl' : nonUnitsIn R = spanIn R (Mk' ∪ Set.range c.y) := c.maxl.trans (htr _)
  set Hk : Set K := {f | f ∈ A ∧ f ∈ nonUnitsIn R ∧ IsHomogeneous Gr f}
  have hM' : Mk' ⊆ nonUnitsIn R := fun f hf => by
    rw [hmaxl']; exact subset_spanIn R _ (Or.inl hf)
  have hy : ∀ i, c.y i ∈ nonUnitsIn R := fun i => by
    rw [hmaxl']; exact subset_spanIn R _ (Or.inr ⟨i, rfl⟩)
  obtain ⟨y', hy'H, hy'span⟩ :=
    exists_nonUnitsIn_eq_spanIn_union_of_mem R Mk' Hk c.y hM' (fun f hf => hf.2.1) hy hmaxl' hmax
  obtain ⟨T, hTfin, hThom, hAT⟩ := hGr.gens hGA hA.1
  set Tf := hTfin.toFinset
  have hTf : (Tf : Set K) = T := hTfin.coe_toFinset
  have hTA : Algebra.adjoin k (Tf : Set K) ≤ R := by
    rw [hTf, ← hAT]; exact hAR
  have hloc' : ∀ x ∈ R, ∃ a ∈ Algebra.adjoin k (Tf : Set K), ∃ b ∈ Algebra.adjoin k (Tf : Set K),
      IsUnitIn R b ∧ x = a / b := by
    rw [hTf, ← hAT]; exact hloc.2
  have hgen := adjoin_residue_generators_eq_top R Tf hTA hloc'
  have hp1 : 1 < ringExpChar K := c.dim.1
  have hkK : ringExpChar K = ringExpChar k := Desingularization.LogResolution.ringExpChar_eq_of_algebra k K
  haveI : Fact (ringExpChar K).Prime := ⟨(Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt K hp1).1⟩
  haveI : CharP k (ringExpChar k) := (Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos).2
  haveI : CharP (IsLocalRing.ResidueField R) (ringExpChar K) := by
    rw [hkK]
    exact charP_of_injective_algebraMap (algebraMap k (IsLocalRing.ResidueField R)).injective _
  have hSR : (Tf : Set K) ⊆ R := fun t ht => hTA (Algebra.subset_adjoin ht)
  have hgenE : ∀ E : Subfield (IsLocalRing.ResidueField R),
      Set.range (algebraMap k (IsLocalRing.ResidueField R)) ⊆ E →
      (∀ s (hs : s ∈ (Tf : Set K)), IsLocalRing.residue R ⟨s, hSR hs⟩ ∈ E) → ∀ x, x ∈ E := by
    intro E hkE hTE x
    let E' : IntermediateField k (IsLocalRing.ResidueField R) :=
      { E with algebraMap_mem' := fun a => hkE ⟨a, rfl⟩ }
    have hle : IntermediateField.adjoin k (Set.range fun t : {x // x ∈ Tf} =>
        IsLocalRing.residue R ⟨t.1, hTA (Algebra.subset_adjoin t.2)⟩) ≤ E' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨t, rfl⟩
      exact hTE t.1 t.2
    rw [hgen] at hle
    exact hle (IntermediateField.mem_top (x := x))
  obtain ⟨W', hW'T, hres'⟩ := exists_isResiduePBasisLift_mem R c.W c.res (Tf : Set K) hSR hgenE
  obtain ⟨a₀, ha₀, hcof, hrad⟩ := c.bdry
  have hrad' : radicalIn R (π R) = radicalIn R {((∏ i, e' i ^ a₀ i : Kˣ) : K)} := by
    rw [hrad]
    have hsp : spanIn R {LogCharts.laurentMonomial c.e a₀} = spanIn R {LogCharts.laurentMonomial e' a₀} := by
      apply spanIn_eq_of_subset_of_subset
      · intro f hf
        rw [Set.mem_singleton_iff.1 hf]
        have := mul_mem_spanIn (he'u a₀).1
          (subset_spanIn R {LogCharts.laurentMonomial e' a₀} (Set.mem_singleton _))
        rwa [div_mul_cancel₀ _ (laurentMonomial_ne_zero e' a₀)] at this
      · intro f hf
        rw [Set.mem_singleton_iff.1 hf]
        have := mul_mem_spanIn (isUnitIn_inv (he'u a₀)).1
          (subset_spanIn R {LogCharts.laurentMonomial c.e a₀} (Set.mem_singleton _))
        rwa [inv_div, div_mul_cancel₀ _ (laurentMonomial_ne_zero c.e a₀)] at this
    ext f
    exact ⟨fun ⟨hf, n, hn⟩ => ⟨hf, n, (congrArg (f ^ n ∈ ·) hsp).mp hn⟩,
      fun ⟨hf, n, hn⟩ => ⟨hf, n, (congrArg (f ^ n ∈ ·) hsp).mpr hn⟩⟩
  let c' : LogCoordinates R (π R) :=
    { r := c.r, c := c.c, d := c.d, e := e', Q := c.Q, y := y', W := W', fg := c.fg,
      sat := c.sat, gen := c.gen, maxl := hy'span, res := hres', dim := c.dim,
      bdry := ⟨a₀, ha₀, hcof, hrad'⟩ }
  refine ⟨c', he'hom, fun i => ?_, fun i => ?_, rfl, fun a => ?_⟩
  · rcases hy'H i with h | h
    · exact h.2.2
    · show IsHomogeneous Gr (y' i)
      rw [h]
      exact ⟨0, (Gr.pc 0).zero_mem⟩
  · show IsHomogeneous Gr (W' i)
    rcases hW'T i with h | ⟨a, ha⟩
    · exact hThom _ (by rw [← hTf]; exact h)
    · rw [← ha, Algebra.algebraMap_eq_smul_one]
      exact ⟨0, (Gr.pc 0).smul_mem a Gr.one⟩
  · simp [c']

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
