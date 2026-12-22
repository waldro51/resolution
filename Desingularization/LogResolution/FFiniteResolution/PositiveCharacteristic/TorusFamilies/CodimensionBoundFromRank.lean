module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RankCodimension
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section

section SeriesWithCoefficients

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LeadingCoeffsIndependence
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem apply_zero (w : SeminormPoint k K) : w.v 0 = 0 :=
  (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem apply_le_one_of_hasCenter {w : SeminormPoint k K} {z : Subalgebra k K} (hc : w.HasCenterOn z) {x : K} (hx : x ∈ z) :
    w.v x ≤ 1 := (hc.2 x hx).1

theorem apply_eq_one_of_isUnitIn {w : SeminormPoint k K} {z : Subalgebra k K} (hc : w.HasCenterOn z) {x : K} (hx : IsUnitIn z x) :
    w.v x = 1 :=
  le_antisymm (hc.2 x hx.1).1 (not_lt.1 fun h => ((hc.2 x hx.1).2.1 h) hx)

theorem apply_lt_one_of_not_isUnitIn {w : SeminormPoint k K} {z : Subalgebra k K} (hc : w.HasCenterOn z) {x : K} (hx : x ∈ z)
    (hu : ¬ IsUnitIn z x) : w.v x < 1 := ((hc.2 x hx).2).2 hu

theorem sum_mem_support_and_apply_le {w : SeminormPoint k K} {ι : Type*} (s : Finset ι) (f : ι → K) (t : ℝ) (ht : 0 ≤ t)
    (hf : ∀ i ∈ s, f i ∈ w.R ∧ w.v (f i) ≤ t) : (∑ i ∈ s, f i) ∈ w.R ∧ w.v (∑ i ∈ s, f i) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ⟨w.R.zero_mem, by rw [apply_zero]; exact ht⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact ⟨w.R.add_mem h1.1 h2.1, (w.add _ h1.1 _ h2.1).trans (max_le h1.2 h2.2)⟩

theorem sum_mem_support_and_apply_lt {w : SeminormPoint k K} {ι : Type*} (s : Finset ι) (f : ι → K) (t : ℝ) (ht : 0 < t)
    (hf : ∀ i ∈ s, f i ∈ w.R ∧ w.v (f i) < t) : (∑ i ∈ s, f i) ∈ w.R ∧ w.v (∑ i ∈ s, f i) < t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ⟨w.R.zero_mem, by rw [apply_zero]; exact ht⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact ⟨w.R.add_mem h1.1 h2.1, (w.add _ h1.1 _ h2.1).trans_lt (max_lt h1.2 h2.2)⟩

noncomputable def seriesWithCoeffsIn (σ : Type) (z : Subalgebra k K) : Subring (MvPowerSeries σ K) :=
  (MvPowerSeries.map (σ := σ) (z.val : z →ₐ[k] K).toRingHom).range

theorem hasCoeffsIn_iff_mem_seriesWithCoeffsIn {σ : Type} (z : Subalgebra k K) (P : MvPowerSeries σ K) :
    HasCoeffsIn (z : Set K) P ↔ P ∈ seriesWithCoeffsIn σ z := by
  constructor
  · intro h
    have h' : ∀ d, coeff d P ∈ z := h
    refine ⟨((fun d => ⟨coeff d P, h' d⟩ : (σ →₀ ℕ) → z) : MvPowerSeries σ z), ?_⟩
    ext d
    rfl
  · rintro ⟨P', rfl⟩ d
    rw [MvPowerSeries.coeff_map]
    exact (coeff d P').2

theorem mem_spanIn_singleton {S : Subalgebra k K} {n f : K} :
    f ∈ spanIn S {n} ↔ ∃ a ∈ S, f = a * n := by
  simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

theorem spanIn_subset_radicalIn {S S' : Subalgebra k K} (hle : S ≤ S') {n : K} {I : Set K}
    (hI : I ⊆ radicalIn S {n}) (hn : n ∈ S) : spanIn S' I ⊆ radicalIn S' {n} := by
  classical
  let n' : S' := ⟨n, hle hn⟩
  let J : Ideal S' := (Ideal.span {n'}).radical
  have key : ∀ f : S', f ∈ J ↔ (f : K) ∈ radicalIn S' {n} := by
    intro f
    constructor
    · rintro ⟨m, hm⟩
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hm
      refine ⟨f.2, m, mem_spanIn_singleton.2 ⟨a, a.2, ?_⟩⟩
      have := congrArg (fun x : S' => (x : K)) ha
      simpa [n'] using this.symm
    · rintro ⟨_, m, hm⟩
      obtain ⟨a, ha, he⟩ := mem_spanIn_singleton.1 hm
      refine ⟨m, Ideal.mem_span_singleton'.2 ⟨⟨a, ha⟩, Subtype.ext ?_⟩⟩
      simp [n', he]
  intro f hf
  simp only [spanIn, SetLike.mem_coe] at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨hxS, m, hm⟩ := hI hx
    obtain ⟨a, ha, he⟩ := mem_spanIn_singleton.1 hm
    exact ⟨hle hxS, m, mem_spanIn_singleton.2 ⟨a, hle ha, he⟩⟩
  | zero => exact ⟨S'.zero_mem, 1, mem_spanIn_singleton.2 ⟨0, S'.zero_mem, by simp⟩⟩
  | add x y _ _ hx hy =>
    have := J.add_mem ((key ⟨x, hx.1⟩).2 hx) ((key ⟨y, hy.1⟩).2 hy)
    simpa using (key _).1 this
  | smul a x _ hx =>
    have := J.mul_mem_left a ((key ⟨x, hx.1⟩).2 hx)
    simpa [Subalgebra.smul_def] using (key _).1 this

theorem mem_monomials_of_le {π : IdealSheaf k K} {S S' : Subalgebra k K} (hle : S ≤ S')
    (hπ : π S' = spanIn S' (π S)) {n : K} (hn : n ∈ monomials π S) : n ∈ monomials π S' :=
  ⟨hle hn.1, hn.2.1, by rw [hπ]; exact spanIn_subset_radicalIn hle hn.2.2 hn.1⟩

theorem isUnitIn_of_mem_monomials {π : IdealSheaf k K} {S S' : Subalgebra k K} (hle : S ≤ S')
    (hπ : π S' = spanIn S' (π S)) {n : K} (hn : n ∈ monomials π S) (h1 : (1 : K) ∈ π S') :
    IsUnitIn S' n := by
  obtain ⟨_, m, hm⟩ := (mem_monomials_of_le hle hπ hn).2.2 h1
  rw [one_pow] at hm
  obtain ⟨a, ha, he⟩ := mem_spanIn_singleton.1 hm
  refine ⟨hle hn.1, hn.2.1, ?_⟩
  rw [inv_eq_of_mul_eq_one_left he.symm]
  exact ha

theorem mul_mem_monomials_of_isUnitIn {π : IdealSheaf k K} {S : Subalgebra k K} {m u : K} (hm : m ∈ monomials π S)
    (hu : IsUnitIn S u) : m * u ∈ monomials π S := by
  refine ⟨S.mul_mem hm.1 hu.1, mul_ne_zero hm.2.1 hu.2.1, fun f hf => ?_⟩
  obtain ⟨hfS, e, he⟩ := hm.2.2 hf
  obtain ⟨a, ha, hae⟩ := mem_spanIn_singleton.1 he
  refine ⟨hfS, e, mem_spanIn_singleton.2 ⟨a * u⁻¹, S.mul_mem ha hu.2.2, ?_⟩⟩
  rw [hae]
  field_simp [hu.2.1]

theorem gaussNorm_eq_one {σ : Type} {w : SeminormPoint k K} (P : MvPowerSeries σ K)
    (hP : ∀ d, w.v (coeff d P) ≤ 1) (d₀ : σ →₀ ℕ) (h₀ : w.v (coeff d₀ P) = 1) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w P = 1 := by
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm
  have hb : BddAbove (Set.range fun d => w.v (coeff d P)) := ⟨1, by rintro _ ⟨d, rfl⟩; exact hP d⟩
  exact le_antisymm (ciSup_le hP) (h₀ ▸ le_ciSup hb d₀)

theorem gaussNorm_C_mul {σ : Type} {w : SeminormPoint k K} {a : K} (ha : a ∈ w.R) (P : MvPowerSeries σ K)
    (hP : ∀ d, coeff d P ∈ w.R ∧ w.v (coeff d P) ≤ 1) (d₀ : σ →₀ ℕ) (h₀ : w.v (coeff d₀ P) = 1) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (C a * P) = w.v a := by
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm
  have e : ∀ d, w.v (coeff d (C a * P)) = w.v a * w.v (coeff d P) := fun d => by
    rw [coeff_C_mul]; exact w.mul _ ha _ (hP d).1
  simp_rw [e]
  have hb : BddAbove (Set.range fun d => w.v a * w.v (coeff d P)) :=
    ⟨w.v a, by rintro _ ⟨d, rfl⟩; exact mul_le_of_le_one_right (w.nonneg a) (hP d).2⟩
  refine le_antisymm (ciSup_le fun d => mul_le_of_le_one_right (w.nonneg a) (hP d).2) ?_
  have := le_ciSup hb d₀
  simp only [h₀, mul_one] at this
  exact this

theorem hasUnitCoeff_of_mul {σ : Type} {w : SeminormPoint k K} {z : Subalgebra k K} (hc : w.HasCenterOn z)
    {P Q : MvPowerSeries σ K} (hP : HasCoeffsIn (z : Set K) P) (hQ : HasCoeffsIn (z : Set K) Q)
    (h : HasUnitCoeff z (P * Q)) : HasUnitCoeff z P := by
  classical
  by_contra hn
  obtain ⟨d, hd⟩ := h
  have hlt : ∀ e, w.v (coeff e P) < 1 := fun e => apply_lt_one_of_not_isUnitIn hc (hP e) (fun hu => hn ⟨e, hu⟩)
  rw [coeff_mul] at hd
  have hs := sum_mem_support_and_apply_lt (w := w) (Finset.HasAntidiagonal.antidiagonal d) (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) => coeff p.1 P * coeff p.2 Q) 1 one_pos
    (fun p _ => ⟨hc.1 (z.mul_mem (hP _) (hQ _)), by
      rw [w.mul _ (hc.1 (hP _)) _ (hc.1 (hQ _))]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (w.nonneg _) (apply_le_one_of_hasCenter hc (hQ _))) (hlt _)⟩)
  have := apply_eq_one_of_isUnitIn hc hd
  linarith [hs.2]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LeadingCoeffsIndependence

end SeriesWithCoefficients

section UnitDeterminantLocalRing

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LeadingCoeffsIndependence

theorem exists_isUnit_det_of_isLocalRing {R : Type*} [CommRing R] [IsLocalRing R] {B M : Type*} [Fintype B] [DecidableEq B]
    (h : B → M → R) (hind : ∀ c : B → R, (∃ b, IsUnit (c b)) → ∃ d, IsUnit (∑ b, c b * h b d)) :
    ∃ e : B → M, IsUnit (Matrix.det (Matrix.of fun β b => h b (e β))) := by
  classical
  let r := IsLocalRing.residue R
  let u : M → (B → IsLocalRing.ResidueField R) := fun d b => r (h b d)
  have hspan : Submodule.span (IsLocalRing.ResidueField R) (Set.range u) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    let cbar : B → IsLocalRing.ResidueField R := fun b => φ (fun j => if b = j then 1 else 0)
    have hφx : ∀ x, φ x = ∑ b, cbar b * x b := fun x => by
      rw [LinearMap.pi_apply_eq_sum_univ φ x]
      exact Finset.sum_congr rfl fun b _ => by rw [smul_eq_mul, mul_comm]
    have hne0 : ∃ b, cbar b ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hφ0
      apply LinearMap.ext
      intro x
      rw [hφx]
      simp [hall]
    choose c hc using fun b => IsLocalRing.residue_surjective (cbar b)
    obtain ⟨b₀, hb₀⟩ := hne0
    obtain ⟨d, hd⟩ := hind c ⟨b₀, (IsLocalRing.residue_ne_zero_iff_isUnit (c b₀)).1
      (by rw [hc]; exact hb₀)⟩
    have h0 : r (∑ b, c b * h b d) = 0 := by
      rw [map_sum]
      simp_rw [map_mul]
      have e1 : (∑ b, r (c b) * r (h b d)) = φ (u d) := by
        rw [hφx]
        exact Finset.sum_congr rfl fun b _ => by rw [hc]
      rw [e1]
      exact LinearMap.mem_ker.1 (hφ (Submodule.subset_span ⟨d, rfl⟩))
    exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).2 hd) h0
  obtain ⟨s, hsu, hss, hsli⟩ := exists_linearIndependent (IsLocalRing.ResidueField R) (Set.range u)
  rw [hspan] at hss
  let bs := Module.Basis.mk hsli (by rw [Subtype.range_coe, hss])
  haveI : Finite s := Module.Finite.finite_basis bs
  haveI : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = Fintype.card B := by
    have := Module.finrank_eq_card_basis bs
    rw [Module.finrank_fintype_fun_eq_card] at this
    exact this.symm
  let eq : B ≃ s := Fintype.equivOfCardEq hcard.symm
  have hex : ∀ β, ∃ d, u d = (eq β : B → IsLocalRing.ResidueField R) := fun β => hsu (eq β).2
  choose e he using hex
  refine ⟨e, ?_⟩
  have hli : LinearIndependent (IsLocalRing.ResidueField R)
      (fun β => (Matrix.of fun β b => r (h b (e β))) β) := by
    have : (fun β => (Matrix.of fun β b => r (h b (e β))) β) = (Subtype.val ∘ eq) := by
      funext β
      simp only [Function.comp]
      rw [← he β]
      rfl
    rw [this]
    exact hsli.comp eq eq.injective
  have hu := Matrix.linearIndependent_rows_iff_isUnit.1 hli
  rw [Matrix.isUnit_iff_isUnit_det] at hu
  have : (Matrix.of fun β b => r (h b (e β))) = r.mapMatrix (Matrix.of fun β b => h b (e β)) := by
    ext; rfl
  rw [this, ← RingHom.map_det] at hu
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 hu.ne_zero

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LeadingCoeffsIndependence

end UnitDeterminantLocalRing

section BoxExponent

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LeadingCoeffsIndependence
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnit_iff_isUnitIn {z : Subalgebra k K} (a : z) : IsUnit a ↔ IsUnitIn z (a : K) := by
  constructor
  · intro ha
    obtain ⟨b, hb⟩ := ha.exists_right_inv
    have hb' : (a : K) * (b : K) = 1 := by
      have := congrArg (fun x : z => (x : K)) hb
      simpa using this
    have ha0 : (a : K) ≠ 0 := left_ne_zero_of_mul_eq_one hb'
    refine ⟨a.2, ha0, ?_⟩
    rw [inv_eq_of_mul_eq_one_right hb']
    exact b.2
  · intro h
    exact isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹, h.2.2⟩, Subtype.ext (by simp [mul_inv_cancel₀ h.2.1])⟩

theorem isLocalRing_of_hasCenter {w : SeminormPoint k K} {z : Subalgebra k K} (hc : w.HasCenterOn z) : IsLocalRing z := by
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb
  have ha' : w.v a < 1 := apply_lt_one_of_not_isUnitIn hc a.2 (fun h => ha ((isUnit_iff_isUnitIn a).2 h))
  have hb' : w.v b < 1 := apply_lt_one_of_not_isUnitIn hc b.2 (fun h => hb ((isUnit_iff_isUnitIn b).2 h))
  intro hab
  have h1 := apply_eq_one_of_isUnitIn hc ((isUnit_iff_isUnitIn _).1 hab)
  have h2 := w.add _ (hc.1 a.2) _ (hc.1 b.2)
  simp only [Subalgebra.coe_add] at h1
  rw [h1] at h2
  exact absurd h2 (not_le.2 (max_lt ha' hb'))

noncomputable def boxExponent {ρ D : ℕ} (b : Fin ρ → Fin (D + 1)) : Fin ρ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (b i : ℕ))

theorem boxExponent_apply {ρ D : ℕ} (b : Fin ρ → Fin (D + 1)) (i : Fin ρ) : boxExponent b i = b i := by
  simp [boxExponent]

theorem boxExponent_injective {ρ D : ℕ} {b b' : Fin ρ → Fin (D + 1)} (h : boxExponent b = boxExponent b') : b = b' := by
  funext i
  apply Fin.ext
  have := congrArg (fun α => α i) h
  simpa [boxExponent_apply] using this

theorem exists_boxExponent_eq {ρ D : ℕ} {α : Fin ρ →₀ ℕ} (h : ∀ i, α i ≤ D) :
    ∃ b : Fin ρ → Fin (D + 1), boxExponent b = α :=
  ⟨fun i => ⟨α i, Nat.lt_succ_of_le (h i)⟩, by ext i; simp [boxExponent_apply]⟩

theorem sum_support_eq_sum_boxExponent {ρ D : ℕ} {X : Type*} [AddCommMonoid X] (q : MvPolynomial (Fin ρ) K)
    (f : (Fin ρ →₀ ℕ) → X) (hf : ∀ α, q.coeff α = 0 → f α = 0)
    (hb : ∀ α ∈ q.support, ∀ i, α i ≤ D) :
    ∑ α ∈ q.support, f α = ∑ b : Fin ρ → Fin (D + 1), f (boxExponent b) := by
  classical
  rw [← Finset.sum_image (s := Finset.univ) (g := boxExponent) (fun b _ b' _ h => boxExponent_injective h)]
  refine Finset.sum_subset ?_ ?_
  · intro α hα
    obtain ⟨b, hb'⟩ := exists_boxExponent_eq (hb α hα)
    exact Finset.mem_image.2 ⟨b, Finset.mem_univ _, hb'⟩
  · intro α _ hα
    exact hf α (by simpa [MvPolynomial.mem_support_iff] using hα)

theorem le_of_mem_support_of_degreeOf_le {ρ D : ℕ} (q : MvPolynomial (Fin ρ) K) (hdeg : ∀ i, q.degreeOf i ≤ D) :
    ∀ α ∈ q.support, ∀ i, α i ≤ D :=
  fun α hα i => (MvPolynomial.monomial_le_degreeOf i hα).trans (hdeg i)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LeadingCoeffsIndependence

end BoxExponent

section LeadingCoefficientsIndependence

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LeadingCoeffsIndependence
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def monomialProduct {σ : Type} {ρ : ℕ} (F G : Fin ρ → MvPowerSeries σ K) (D : ℕ) (α : Fin ρ →₀ ℕ) :
    MvPowerSeries σ K := ∏ i, F i ^ α i * G i ^ (D - α i)

theorem hasCoeffsIn_monomialProduct {σ : Type} {z : Subalgebra k K} {ρ : ℕ} {F G : Fin ρ → MvPowerSeries σ K}
    (hF : ∀ i, HasCoeffsIn (z : Set K) (F i)) (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (D : ℕ)
    (α : Fin ρ →₀ ℕ) : HasCoeffsIn (z : Set K) (monomialProduct F G D α) := by
  rw [hasCoeffsIn_iff_mem_seriesWithCoeffsIn]
  exact Subring.prod_mem _ fun i _ => Subring.mul_mem _
    (Subring.pow_mem _ ((hasCoeffsIn_iff_mem_seriesWithCoeffsIn _ _).1 (hF i)) _) (Subring.pow_mem _ ((hasCoeffsIn_iff_mem_seriesWithCoeffsIn _ _).1 (hG i)) _)

theorem coeff_sum_support_eq_sum_boxExponent {σ : Type} {ρ : ℕ} (F G : Fin ρ → MvPowerSeries σ K) (D : ℕ)
    (p : MvPolynomial (Fin ρ) K) (hp : ∀ i, p.degreeOf i ≤ D) (d : σ →₀ ℕ) :
    coeff d (∑ α ∈ p.support, C (p.coeff α) * monomialProduct F G D α) =
      ∑ b : Fin ρ → Fin (D + 1), p.coeff (boxExponent b) * coeff d (monomialProduct F G D (boxExponent b)) := by
  rw [map_sum, sum_support_eq_sum_boxExponent p _ (fun α h0 => by simp [h0]) (le_of_mem_support_of_degreeOf_le p hp)]
  simp only [coeff_C_mul]

theorem leadingCoeffsAlgIndependent_of_ratiosAlgIndependent {σ : Type} {w : SeminormPoint k K} {z : Subalgebra k K} (hc : w.HasCenterOn z) {ρ : ℕ}
    {F G : Fin ρ → MvPowerSeries σ K} (h : RatiosAlgIndependent z F G) : LeadingCoeffsAlgIndependent w F G := by
  classical
  have := isLocalRing_of_hasCenter hc
  intro D q hq hα₀ hdeg
  show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (∑ α ∈ q.support, C (q.coeff α) * monomialProduct F G D α) = 1
  have hHz : ∀ α d, coeff d (monomialProduct F G D α) ∈ z :=
    fun α => hasCoeffsIn_monomialProduct (fun i => (h.1 i).1) (fun i => (h.1 i).2.1) D α
  let hh : (Fin ρ → Fin (D + 1)) → (σ →₀ ℕ) → z := fun b d => ⟨coeff d (monomialProduct F G D (boxExponent b)), hHz _ d⟩
  obtain ⟨e, he⟩ := exists_isUnit_det_of_isLocalRing hh (by
    rintro c ⟨b₁, hb₁⟩
    let qc : MvPolynomial (Fin ρ) K := ∑ b, MvPolynomial.monomial (boxExponent b) (c b : K)
    have hqc : ∀ b, qc.coeff (boxExponent b) = c b := by
      intro b
      simp only [qc, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'
        rw [if_neg (fun h => hb' (boxExponent_injective h))]
      · simp
    have hqc0 : ∀ α, (∀ b : Fin ρ → Fin (D + 1), boxExponent b ≠ α) → qc.coeff α = 0 := by
      intro α hα
      simp only [qc, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      exact Finset.sum_eq_zero fun b _ => by simp [hα b]
    have hqz : ∀ α, qc.coeff α ∈ z := by
      intro α
      by_cases hα : ∃ b : Fin ρ → Fin (D + 1), boxExponent b = α
      · obtain ⟨b, rfl⟩ := hα
        rw [hqc]
        exact (c b).2
      · push Not at hα
        rw [hqc0 α hα]
        exact z.zero_mem
    have hdegc : ∀ i, qc.degreeOf i ≤ D := by
      intro i
      refine MvPolynomial.degreeOf_le_iff.2 fun α hα => ?_
      by_cases hb : ∃ b : Fin ρ → Fin (D + 1), boxExponent b = α
      · obtain ⟨b, rfl⟩ := hb
        rw [boxExponent_apply]
        exact Nat.lt_succ_iff.1 (b i).2
      · push Not at hb
        exact absurd (hqc0 α hb) (MvPolynomial.mem_support_iff.1 hα)
    obtain ⟨d, hd⟩ := h.2 D qc hqz ⟨boxExponent b₁, by rw [hqc]; exact (isUnit_iff_isUnitIn _).1 hb₁⟩ hdegc
    refine ⟨d, (isUnit_iff_isUnitIn _).2 ?_⟩
    have e1 : coeff d (homogenizedSum qc D F G) = ∑ b, (c b : K) * coeff d (monomialProduct F G D (boxExponent b)) := by
      rw [show homogenizedSum qc D F G = ∑ α ∈ qc.support, C (qc.coeff α) * monomialProduct F G D α from rfl,
        coeff_sum_support_eq_sum_boxExponent F G D qc hdegc d]
      simp only [hqc]
    rw [e1] at hd
    convert hd using 1
    simp [hh])
  let P : Matrix (Fin ρ → Fin (D + 1)) (Fin ρ → Fin (D + 1)) z := Matrix.of fun β b => hh b (e β)
  have hdetU : IsUnitIn z ((P.det : z) : K) := (isUnit_iff_isUnitIn _).1 he
  have hadj : ∀ b₀ b, ∑ β, ((P.adjugate b₀ β : z) : K) * coeff (e β) (monomialProduct F G D (boxExponent b)) =
      if b₀ = b then ((P.det : z) : K) else 0 := by
    intro b₀ b
    have h1 : (P.adjugate * P) b₀ b = (P.det • (1 : Matrix _ _ z)) b₀ b := by rw [Matrix.adjugate_mul]
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h1
    have h2 := congrArg (fun x : z => (x : K)) h1
    simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul] at h2
    rw [show (∑ β, ((P.adjugate b₀ β : z) : K) * coeff (e β) (monomialProduct F G D (boxExponent b))) =
      ∑ β, ((P.adjugate b₀ β : z) : K) * ((P β b : z) : K) from rfl, h2]
    split_ifs <;> simp
  have hSc : ∀ d, coeff d (∑ α ∈ q.support, C (q.coeff α) * monomialProduct F G D α) ∈ w.R ∧
      w.v (coeff d (∑ α ∈ q.support, C (q.coeff α) * monomialProduct F G D α)) ≤ 1 := by
    intro d
    rw [coeff_sum_support_eq_sum_boxExponent F G D q hdeg d]
    exact sum_mem_support_and_apply_le _ _ 1 zero_le_one fun b _ => ⟨w.R.mul_mem (hq _).1 (hc.1 (hHz _ _)), by
      rw [w.mul _ (hq _).1 _ (hc.1 (hHz _ _))]
      exact mul_le_one₀ (hq _).2 (w.nonneg _) (apply_le_one_of_hasCenter hc (hHz _ _))⟩
  by_contra hne
  have hlt : ∀ d, w.v (coeff d (∑ α ∈ q.support, C (q.coeff α) * monomialProduct F G D α)) < 1 := by
    intro d
    by_contra hge
    exact hne (gaussNorm_eq_one _ (fun d => (hSc d).2) d (le_antisymm (hSc d).2 (not_lt.1 hge)))
  obtain ⟨α₀, hα₀⟩ := hα₀
  have hα₀s : α₀ ∈ q.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    rw [h0, apply_zero] at hα₀
    exact zero_ne_one hα₀
  obtain ⟨b₀, hb₀⟩ := exists_boxExponent_eq (le_of_mem_support_of_degreeOf_le q hdeg α₀ hα₀s)
  have hid : ∑ β, ((P.adjugate b₀ β : z) : K) * coeff (e β) (∑ α ∈ q.support, C (q.coeff α) * monomialProduct F G D α) =
      ((P.det : z) : K) * q.coeff (boxExponent b₀) := by
    simp_rw [coeff_sum_support_eq_sum_boxExponent F G D q hdeg, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ b, ∑ β, ((P.adjugate b₀ β : z) : K) * (q.coeff (boxExponent b) * coeff (e β) (monomialProduct F G D (boxExponent b))) =
        q.coeff (boxExponent b) * (if b₀ = b then ((P.det : z) : K) else 0) := by
      intro b
      rw [← hadj b₀ b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by ring
    simp_rw [this]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have hv1 : w.v (((P.det : z) : K) * q.coeff (boxExponent b₀)) = 1 := by
    rw [w.mul _ (hc.1 hdetU.1) _ (hq _).1, apply_eq_one_of_isUnitIn hc hdetU, hb₀, hα₀, one_mul]
  have hv2 := sum_mem_support_and_apply_lt (w := w) Finset.univ
    (fun β => ((P.adjugate b₀ β : z) : K) * coeff (e β) (∑ α ∈ q.support, C (q.coeff α) * monomialProduct F G D α))
    1 one_pos (fun β _ => ⟨w.R.mul_mem (hc.1 (P.adjugate b₀ β).2) (hSc _).1, by
      rw [w.mul _ (hc.1 (P.adjugate b₀ β).2) _ (hSc _).1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (w.nonneg _) (apply_le_one_of_hasCenter hc (P.adjugate b₀ β).2))
        (hlt _)⟩)
  rw [hid, hv1] at hv2
  exact lt_irrefl _ hv2.2

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LeadingCoeffsIndependence

end LeadingCoefficientsIndependence

section IndependentLeadingMonomials

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LeadingCoeffsIndependence
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_one (z : Subalgebra k K) : IsUnitIn z 1 :=
  ⟨z.one_mem, one_ne_zero, by rw [inv_one]; exact z.one_mem⟩

theorem hasUnitCoeff_of_ratiosAlgIndependent {σ : Type} {w : SeminormPoint k K} {z : Subalgebra k K} (hc : w.HasCenterOn z) {ρ : ℕ}
    {F G : Fin ρ → MvPowerSeries σ K} (h : RatiosAlgIndependent z F G) (i : Fin ρ) : HasUnitCoeff z (F i) := by
  classical
  have hF := fun j => (h.1 j).1
  have hG := fun j => (h.1 j).2.1
  let q : MvPolynomial (Fin ρ) K := MvPolynomial.monomial (Finsupp.single i 1) 1
  have hq : ∀ α, q.coeff α ∈ z := fun α => by
    simp only [q, MvPolynomial.coeff_monomial]
    split_ifs
    exacts [z.one_mem, z.zero_mem]
  have hu : ∃ α, IsUnitIn z (q.coeff α) :=
    ⟨Finsupp.single i 1, by simp only [q, MvPolynomial.coeff_monomial, if_pos rfl]; exact isUnitIn_one z⟩
  have hsupp : q.support = {Finsupp.single i 1} := by
    simp only [q, MvPolynomial.support_monomial, if_neg one_ne_zero]
  have hd : ∀ j, q.degreeOf j ≤ 1 := fun j => MvPolynomial.degreeOf_le_iff.2 fun α hα => by
    rw [hsupp, Finset.mem_singleton] at hα
    subst hα
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  have h2 := h.2 1 q hq hu hd
  have e : homogenizedSum q 1 F G = F i * ∏ j ∈ Finset.univ.erase i,
      (F j ^ (Finsupp.single i 1 : Fin ρ →₀ ℕ) j * G j ^ (1 - (Finsupp.single i 1 : Fin ρ →₀ ℕ) j)) := by
    unfold homogenizedSum
    rw [hsupp, Finset.sum_singleton]
    simp only [q, MvPolynomial.coeff_monomial, if_pos rfl, map_one, one_mul]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp
  rw [e] at h2
  refine hasUnitCoeff_of_mul hc (hF i) ?_ h2
  rw [hasCoeffsIn_iff_mem_seriesWithCoeffsIn]
  exact Subring.prod_mem _ fun j _ => Subring.mul_mem _
    (Subring.pow_mem _ ((hasCoeffsIn_iff_mem_seriesWithCoeffsIn _ _).1 (hF j)) _) (Subring.pow_mem _ ((hasCoeffsIn_iff_mem_seriesWithCoeffsIn _ _).1 (hG j)) _)

theorem gaussNorm_eq_apply {σ : Type} {w : SeminormPoint k K} {z : Subalgebra k K} (hc : w.HasCenterOn z) {n : K}
    (hn : n ∈ z) (hn0 : n ≠ 0) (P : MvPowerSeries σ K) (hP : HasCoeffsIn (z : Set K) (C n⁻¹ * P))
    (hU : HasUnitCoeff z (C n⁻¹ * P)) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w P = w.v n := by
  obtain ⟨d₀, hd₀⟩ := hU
  have e : P = C n * (C n⁻¹ * P) := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hn0, map_one, one_mul]
  rw [e]
  exact gaussNorm_C_mul (hc.1 hn) _ (fun d => ⟨hc.1 (hP d), apply_le_one_of_hasCenter hc (hP d)⟩) d₀ (apply_eq_one_of_isUnitIn hc hd₀)

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem hasCenter_of_dominates {η : SeminormPoint k K} {ξ R : Subalgebra k K} (hc : η.HasCenterOn ξ) (hd : Dominates ξ R) :
    η.HasCenterOn R := by
  refine ⟨hd.1.trans hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_, ?_⟩⟩
  · intro hlt hu
    exact (hc.2 f (hd.1 hf)).2.1 hlt ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro hnu
    exact (hc.2 f (hd.1 hf)).2.2 (hd.2 ⟨hf, hnu⟩).2

theorem exists_leadingCoeffsAlgIndependent_monomials (hI : BirationalSubalgebras.IdealSheafProperties k) {π : IdealSheaf k K} {W'' : BirationalSpace k K} (hW'' : IsNormalSeparatedVariety W'') (hπ : IsCoherentIdeal W'' π)
    {w η : SeminormPoint k K} {z ξ : Subalgebra k K} (hz : z ∈ W'') (hξ : ξ ∈ W'') (hwR : w.R ∈ W'')
    (hw1 : (1 : K) ∈ π w.R) (hcz : w.HasCenterOn z) (hzξ : z ≤ ξ) {l : List (LocalPresentation k K)}
    (hA : ∀ f ∈ z, η.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w ((wordExpansion l).τ f)) (hB : IsGenericTranslate (wordExpansion l).τ z ξ)
    {m ρ : ℕ} {n u n' u' : Fin ρ → K} (htr : Algebra.trdeg k K ≤ (ρ + m : ℕ))
    (hmem : ∀ i, n i ∈ monomials π z ∧ n' i ∈ monomials π z ∧ u i ∈ z ∧ u' i ∈ z ∧
      HasUnitCoeff z ((wordExpansion l).τ (u i)) ∧ HasUnitCoeff z ((wordExpansion l).τ (u' i)))
    (hrk : RatiosAlgIndependent z (fun i => C (n i)⁻¹ * (wordExpansion l).τ (n i * u i))
      (fun i => C (n' i)⁻¹ * (wordExpansion l).τ (n' i * u' i))) :
    ∃ (ρ : ℕ) (n d a b : Fin ρ → K), Algebra.trdeg k K ≤ (ρ + m : ℕ) ∧
      (∀ i, n i ∈ z ∧ d i ∈ z ∧ n i ∈ monomials π ξ ∧ d i ∈ monomials π ξ ∧
        IsUnitIn w.R (a i) ∧ IsUnitIn w.R (b i) ∧ w.v (a i) = η.v (n i) ∧ w.v (b i) = η.v (d i)) ∧
      LeadingCoeffsAlgIndependent w (fun i => C (a i)⁻¹ * (wordExpansion l).τ (n i)) (fun i => C (b i)⁻¹ * (wordExpansion l).τ (d i)) := by
  have hπξ : π ξ = spanIn ξ (π z) := hI.gen hW'' hπ hz hξ hzξ
  have hπw : π w.R = spanIn w.R (π z) := hI.gen hW'' hπ hz hwR hcz.1
  refine ⟨ρ, fun i => n i * u i, fun i => n' i * u' i, n, n', htr, fun i => ?_, leadingCoeffsAlgIndependent_of_ratiosAlgIndependent hcz hrk⟩
  obtain ⟨hn, hn', hu, hu', hU, hU'⟩ := hmem i
  have huξ : IsUnitIn ξ (u i) := (hB.2 (u i) hu).2 hU
  have hu'ξ : IsUnitIn ξ (u' i) := (hB.2 (u' i) hu').2 hU'
  refine ⟨z.mul_mem hn.1 hu, z.mul_mem hn'.1 hu', mul_mem_monomials_of_isUnitIn (mem_monomials_of_le hzξ hπξ hn) huξ,
    mul_mem_monomials_of_isUnitIn (mem_monomials_of_le hzξ hπξ hn') hu'ξ, isUnitIn_of_mem_monomials hcz.1 hπw hn hw1,
    isUnitIn_of_mem_monomials hcz.1 hπw hn' hw1, ?_, ?_⟩
  · rw [hA _ (z.mul_mem hn.1 hu)]
    exact (gaussNorm_eq_apply hcz hn.1 hn.2.1 _ (hrk.1 i).1 (hasUnitCoeff_of_ratiosAlgIndependent hcz hrk i)).symm
  · rw [hA _ (z.mul_mem hn'.1 hu')]
    exact (gaussNorm_eq_apply hcz hn'.1 hn'.2.1 _ (hrk.1 i).2.1 (hrk.1 i).2.2).symm

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LeadingCoeffsIndependence

end IndependentLeadingMonomials

section CodimensionBoundFromRank

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem codimLEOfRankCodim_of_gaussPointExistsUnique (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) (hGam : BallFamilies.GaussPointProperties k) (hM : BirationalSubalgebras.ModelProperties k)
    (hI : BirationalSubalgebras.IdealSheafProperties k) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CodimLEOfRankCodim k := by
  intro K _ _ j F W V c W' hW hVW hinv hW' w hw z hz hcz m hcod
  rcases hcod with hun | ⟨l, hl, ρ, n, u, n', u', htr, hmem, hrk⟩
  · exact Or.inl ⟨z, hz, hcz, hun⟩
  obtain ⟨⟨η, hη, -⟩, hη2⟩ := hGaussPointExistsUnique K j F W V c hW hVW hinv w hw
  have hηt := (hη2 η hη).1
  obtain ⟨hWvar, -, -, -, htubeW, -⟩ := hM.var hW
  have hηX : η ∈ F.tube F.X := by
    obtain ⟨h1, h2, R, hR, hRc⟩ := hηt
    rw [← htubeW]
    exact ⟨h1, h2, R, hVW.1 hR, hRc⟩
  have fin : ∀ W'', F.IsNormalizedBlowup W'' → z ∈ W'' → ∀ ξ ∈ W'', η.HasCenterOn ξ → ξ ∈ W' →
      (∀ f ∈ z, η.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w ((wordExpansion l).τ f)) → IsGenericTranslate (wordExpansion l).τ z ξ → c.HasCodimLE W' w m := by
    intro W'' hM'' hz'' ξ hξ'' hcξ hξ' hA hB
    obtain ⟨hvar'', -, -, hq'', -, hiff''⟩ := hM.var hM''
    have hwR := (hiff'' w.R).2 ⟨hw.1, hw.2.1⟩
    exact Or.inr ⟨z, hz, hcz, l, hl, η, hη, ξ, hξ', hcξ, LeadingCoeffsIndependence.exists_leadingCoeffsAlgIndependent_monomials hI hvar'' hq''.1 hz'' hξ''
      hwR.1 hwR.2 hcz (LeadingCoeffsIndependence.le_of_mem_spec hB.1) hA hB htr hmem hrk⟩
  rcases hW' with rfl | ⟨J, hJinv, hJcos, rfl⟩
  · obtain ⟨-, -, ξ, hξ, hcξ⟩ := hηt
    obtain ⟨hA, hB⟩ := hGam.gen0 c hW hVW hinv w hw η hη z hz ξ hξ hcz hcξ l hl
    exact fin W hW (hVW.1 hz) ξ (hVW.1 hξ) hcξ hξ hA hB
  · have hne : V.Nonempty := by
      obtain ⟨R, hR, -⟩ := hz
      exact ⟨R, hR⟩
    obtain ⟨hQ', hJ'⟩ := hM.closeUp K j F W V J hW hVW hne hinv ⟨hJinv.1, hJinv.2.1, hJcos⟩
    have hM2 : F.IsNormalizedBlowup (normalizedBlowup W (extendFromOpen V J)) := hM.isModel_normalizedBlowup hW hQ'
    have hsub : normalizedBlowup V J ⊆ normalizedBlowup W (extendFromOpen V J) := by
      rintro R' ⟨R, hR, j0, hj0, hj0ne, A, hA, hR'A, hdom⟩
      refine ⟨R, hVW.1 hR, j0, ?_, hj0ne, A, ?_, hR'A, hdom⟩
      · rw [hJ' R hR]; exact hj0
      · rw [hJ' R hR]; exact hA
    obtain ⟨ξ, ⟨hξ2, hcξ⟩, -⟩ := hM.centre hM2 hηX
    have hξ : ξ ∈ normalizedBlowup V J := by
      obtain ⟨R, hRW, j0, hj0, hj0ne, A, hA, hξA, hdom⟩ := hξ2
      obtain ⟨-, -, ξ₀, hξ₀, hcξ₀⟩ := hηt
      obtain ⟨R₁, -, huniq⟩ := hM.centre hW hηX
      have hRV : R ∈ V := by
        have e1 := huniq R ⟨hRW, LeadingCoeffsIndependence.hasCenter_of_dominates hcξ hdom⟩
        have e2 := huniq ξ₀ ⟨hVW.1 hξ₀, hcξ₀⟩
        rw [e1, ← e2]
        exact hξ₀
      refine ⟨R, hRV, j0, ?_, hj0ne, A, ?_, hξA, hdom⟩
      · rw [← hJ' R hRV]; exact hj0
      · rw [← hJ' R hRV]; exact hA
    obtain ⟨hA, hB⟩ := hGam.gen c hW hVW hinv w hw η hη J hJinv hJcos z hz ξ hξ hcz hcξ l hl
    exact fin _ hM2 (hsub hz) ξ hξ2 hcξ hξ hA hB

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end CodimensionBoundFromRank
