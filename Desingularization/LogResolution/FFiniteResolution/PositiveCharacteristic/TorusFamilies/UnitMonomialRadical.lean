module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChainsAndGaussPoints

@[expose] public section

section ComapSpanRadical

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def comapSpan (R : Subalgebra k K) (J : Set K) : Ideal R :=
  Submodule.comap (Algebra.linearMap R K) (Submodule.span R J)

lemma mem_comapSpan {R : Subalgebra k K} {J : Set K} (x : R) : x ∈ comapSpan R J ↔ (x : K) ∈ spanIn R J := Iff.rfl

lemma mem_radicalIn_iff {R : Subalgebra k K} {J : Set K} {f : K} :
    f ∈ radicalIn R J ↔ ∃ h : f ∈ R, (⟨f, h⟩ : R) ∈ (comapSpan R J).radical := by
  constructor
  · rintro ⟨hf, n, hn⟩
    exact ⟨hf, n, (mem_comapSpan _).2 (by simpa using hn)⟩
  · rintro ⟨hf, n, hn⟩
    exact ⟨hf, n, by simpa [mem_comapSpan] using hn⟩

lemma spanIn_subset_radicalIn {R : Subalgebra k K} {S J : Set K} (h : S ⊆ radicalIn R J) : spanIn R S ⊆ radicalIn R J := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact mem_radicalIn_iff.2 ⟨zero_mem _, Ideal.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := mem_radicalIn_iff.1 hx
    obtain ⟨hy1, hy2⟩ := mem_radicalIn_iff.1 hy
    exact mem_radicalIn_iff.2 ⟨add_mem hx1 hy1, Ideal.add_mem _ hx2 hy2⟩
  | smul a x _ hx =>
    obtain ⟨hx1, hx2⟩ := mem_radicalIn_iff.1 hx
    refine mem_radicalIn_iff.2 ⟨?_, ?_⟩
    · rw [Subalgebra.smul_def]; exact mul_mem a.2 hx1
    · have := Ideal.mul_mem_left _ a hx2
      convert this using 1
      apply Subtype.ext
      simp [Subalgebra.smul_def]

lemma spanIn_subset_of_le {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} : spanIn R S ⊆ spanIn R' S := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  change x ∈ Submodule.span R' S
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    have := Submodule.smul_mem _ (⟨(a : K), h a.2⟩ : R') hx
    convert this using 1
    simp [Subalgebra.smul_def]

lemma radicalIn_subset_of_le {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} : radicalIn R S ⊆ radicalIn R' S := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨h hf, n, spanIn_subset_of_le h hn⟩

lemma subset_radicalIn {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : S ⊆ radicalIn R S :=
  fun f hf => ⟨h hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩

lemma radicalIn_subset_radicalIn_of_subset {R : Subalgebra k K} {I J : Set K} (h : I ⊆ radicalIn R J) : radicalIn R I ⊆ radicalIn R J := by
  rintro f ⟨hf, n, hn⟩
  obtain ⟨_, m, hm⟩ := spanIn_subset_radicalIn h hn
  exact ⟨hf, n * m, by rw [pow_mul]; exact hm⟩

lemma radicalIn_subset {R : Subalgebra k K} {S : Set K} : radicalIn R S ⊆ R := fun _ h => h.1

lemma isUnitIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {f : K} (hf : IsUnitIn R f) : IsUnitIn R' f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩

lemma hasCoeffsIn_mono {σ : Type} {S S' : Set K} (h : S ⊆ S') {F : MvPowerSeries σ K} (hF : HasCoeffsIn S F) : HasCoeffsIn S' F :=
  fun d => h (hF d)

lemma presentationsCommute_mono {R R' : Subalgebra k K} (h : R ≤ R') {p q : LocalPresentation k K} (hc : PresentationsCommute R p q) : PresentationsCommute R' p q := by
  obtain ⟨g, h1, h2, h3⟩ := hc
  exact ⟨g, fun i => ⟨hasCoeffsIn_mono (S := (R : Set K)) h (h1 i).1, (h1 i).2⟩, h2, h3⟩

lemma isReparametrization_mono {R R' : Subalgebra k K} (h : R ≤ R') {N N' : ℕ} {c : Fin N → MvPowerSeries (Fin N') K}
    (hc : IsReparametrization R c) : IsReparametrization R' c := by
  obtain ⟨h1, e, h2⟩ := hc
  exact ⟨fun i => ⟨hasCoeffsIn_mono (S := (R : Set K)) h (h1 i).1, (h1 i).2⟩, e, isUnitIn_mono h h2⟩

lemma le_of_mem_spec (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R :=
  (hB.spec_iff.1 h).2.1

lemma exists_dominates_mem_spec_iff_le (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (hR : IsLocalSubalgebra R) :
    (∃ R₀ ∈ spec A, Dominates R R₀) ↔ A ≤ R := by
  constructor
  · rintro ⟨R₀, h0, hd⟩
    exact (le_of_mem_spec hB h0).trans hd.1
  · intro h
    obtain ⟨R₀, ⟨h0, hd⟩, _⟩ := hB.centre hR h
    exact ⟨R₀, h0, hd⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant

end ComapSpanRadical

section PresentationFamilyLift

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma exists_finite_affineChart_cover_of_fg (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {V' : BirationalSpace k K} (hV' : IsNormalSeparatedVariety V') {A : Subalgebra k K}
    (hA : A.FG) : ∃ (n : ℕ) (g : Fin n → Subalgebra k K), (∀ b, GlobalPresentations.IsAffineChart (g b) ∧ spec (g b) ⊆ V' ∧ A ≤ g b) ∧
      ∀ R ∈ V', A ≤ R → ∃ b, R ∈ spec (g b) := by
  set U : BirationalSpace k K := {R ∈ V' | A ≤ R} with hUdef
  have hU : IsOpenIn U V' := (hV.above hV' hA).1
  obtain ⟨s, hs, hcov⟩ := hV.subcover (W := V') (fun B : {B : Subalgebra k K // GlobalPresentations.IsAffineChart B ∧ spec B ⊆ U} => spec B.1)
    hV' (fun B => ⟨B.2.2.trans hU.1, fun R hR => ⟨B.1, B.2.1, hR, subset_rfl⟩⟩)
  obtain ⟨n, f, hf⟩ := hs.fin_embedding
  refine ⟨n, fun b => (f b).1, fun b => ⟨(f b).2.1, (f b).2.2.trans hU.1, ?_⟩, ?_⟩
  · intro x hx
    show x ∈ (f b).1
    rw [hB.mem_local]
    intro R hR
    exact ((f b).2.2 hR).2 hx
  · intro R hR hAR
    obtain ⟨B, hB1, hRB, hBU⟩ := hU.2 R ⟨hR, hAR⟩
    have h1 : R ∈ ⋃ i : {B : Subalgebra k K // GlobalPresentations.IsAffineChart B ∧ spec B ⊆ U}, spec i.1 :=
      Set.mem_iUnion.2 ⟨⟨B, hB1, hBU⟩, hRB⟩
    rw [hcov] at h1
    simp only [Set.mem_iUnion] at h1
    obtain ⟨i, his, hRi⟩ := h1
    rw [← hf] at his
    obtain ⟨b, rfl⟩ := his
    exact ⟨b, hRi⟩

lemma isAdaptedToChart_of_le (hAlg : CarrierBaseChange k) (hK : PreservationProperties k) {A A' : Subalgebra k K} (p : LocalPresentation k K) (hp : p.IsAdaptedToChart A)
    (hA : GlobalPresentations.IsAffineChart A) (hA' : GlobalPresentations.IsAffineChart A') (hAA : A ≤ A') (hkeep : Preserves p.τ A') : p.IsAdaptedToChart A' := by
  have hkA := (hK.kalg hp).1
  refine hAlg A A' A.val p p (Empty.elim : Empty → K) hp hA' (fun a => hAA a.2) ?_ (fun a => a.elim) ?_ hkeep
  · refine ⟨rfl, fun a => rfl, ⟨(hK.kalg hp).2, rfl⟩, fun f d => ⟨?_, ?_⟩⟩
    · simpa using hkA f.1 f.2 d
    · simp
  · rw [eq_top_iff]
    intro x _
    obtain ⟨a, ha, b, hb, _, rfl⟩ := hA.2.1 x
    have h1 : ∀ y ∈ A, y ∈ IntermediateField.adjoin k (Set.range A.val ∪ Set.range (Empty.elim : Empty → K)) :=
      fun y hy => IntermediateField.subset_adjoin _ _ (Or.inl ⟨⟨y, hy⟩, rfl⟩)
    exact div_mem (h1 a ha) (h1 b hb)

lemma exists_presentationFamily_lift (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hAlg : CarrierBaseChange k) (hK : PreservationProperties k)
    {V V' : BirationalSpace k K} (hVv : IsNormalSeparatedVariety V) (hV' : IsNormalSeparatedVariety V') (hover : LiesOver V' V) (m : PresentationFamily V)
    (hkeep : ∀ R ∈ V', ∀ i, m.A i ≤ R → Preserves (m.p i).τ R) :
    ∃ m' : PresentationFamily V', (∀ R ∈ V', m'.presentationsAt R = m.presentationsAt R) ∧
      ∀ i, ∃ l, m'.p i = m.p l ∧ ∀ R ∈ spec (m'.A i), R ∈ V' ∧ m.A l ≤ R := by
  have hloc : ∀ R ∈ V', IsLocalSubalgebra R := fun R hR => by
    obtain ⟨A, hA, hRA, _⟩ := hV.pt hV' hR
    exact (hB.pt ⟨A, hA, hRA⟩).1
  have hc : ∀ i, ∃ (n : ℕ) (g : Fin n → Subalgebra k K), (∀ b, GlobalPresentations.IsAffineChart (g b) ∧ spec (g b) ⊆ V' ∧ m.A i ≤ g b) ∧
      ∀ R ∈ V', m.A i ≤ R → ∃ b, R ∈ spec (g b) := fun i => exists_finite_affineChart_cover_of_fg hB hV hV' (m.chart i).1.1
  choose n g hg hcov using hc
  have := m.fin
  have halg : ∀ (x : Σ i, Fin (n i)), (m.p x.1).IsAdaptedToChart (g x.1 x.2) := fun x => by
    refine isAdaptedToChart_of_le hAlg hK (m.p x.1) (m.chart x.1).2.2.1 (m.chart x.1).1 (hg x.1 x.2).1 (hg x.1 x.2).2.2 ?_
    intro f hf d
    refine hB.mem_local.2 fun R hR => ?_
    have hR' : R ∈ V' := (hg x.1 x.2).2.1 hR
    have hle : g x.1 x.2 ≤ R := le_of_mem_spec hB hR
    exact hkeep R hR' x.1 ((hg x.1 x.2).2.2.trans hle) f (hle hf) d
  refine ⟨{ ι := (Σ i, Fin (n i)), fin := inferInstance, A := fun x => g x.1 x.2, p := fun x => m.p x.1,
             chart := fun x => ⟨(hg x.1 x.2).1, (hg x.1 x.2).2.1, halg x, (m.chart x.1).2.2.2⟩,
             cover := ?_, compat := ?_ }, ?_, ?_⟩
  · intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := hover R hR
    obtain ⟨i, hi⟩ := m.cover R₀ hR₀
    obtain ⟨b, hb⟩ := hcov i R hR ((le_of_mem_spec hB hi).trans hd.1)
    exact ⟨⟨i, b⟩, hb⟩
  · rintro ⟨i, b⟩ ⟨l, b'⟩ R ⟨h1, h2⟩
    have hR : R ∈ V' := (hg i b).2.1 h1
    obtain ⟨R1, ⟨hR1, hd1⟩, _⟩ := hB.centre (hloc R hR) ((hg i b).2.2.trans (le_of_mem_spec hB h1))
    obtain ⟨R2, ⟨hR2, hd2⟩, _⟩ := hB.centre (hloc R hR) ((hg l b').2.2.trans (le_of_mem_spec hB h2))
    have he : R1 = R2 := hV.dom_eq hVv ((m.chart i).2.1 hR1) ((m.chart l).2.1 hR2) (hloc R hR) hd1 hd2
    subst he
    obtain ⟨hT, c, hc, hf⟩ := m.compat i l R1 ⟨hR1, hR2⟩
    exact ⟨hT, c, isReparametrization_mono hd1.1 hc, hf⟩
  · intro R hR
    ext q
    simp only [PresentationFamily.presentationsAt, Set.mem_ofPred_eq, exists_dominates_mem_spec_iff_le hB (hloc R hR)]
    constructor
    · rintro ⟨⟨i, b⟩, rfl, h⟩
      exact ⟨i, rfl, (hg i b).2.2.trans h⟩
    · rintro ⟨i, rfl, h⟩
      obtain ⟨b, hb⟩ := hcov i R hR h
      exact ⟨⟨i, b⟩, rfl, le_of_mem_spec hB hb⟩
  · rintro ⟨i, b⟩
    exact ⟨i, rfl, fun R hR => ⟨(hg i b).2.1 hR, (hg i b).2.2.trans (le_of_mem_spec hB hR)⟩⟩

lemma exists_presentationFamily_lift_of_eq_empty {V V' : BirationalSpace k K} (hV' : V' = ∅) (m : PresentationFamily V) :
    ∃ m' : PresentationFamily V', (∀ R ∈ V', m'.presentationsAt R = m.presentationsAt R) ∧
      ∀ i, ∃ l, m'.p i = m.p l ∧ ∀ R ∈ spec (m'.A i), R ∈ V' ∧ m.A l ≤ R := by
  subst hV'
  exact ⟨{ ι := Empty, fin := inferInstance, A := fun x => x.elim, p := fun x => x.elim,
            chart := fun x => x.elim, cover := fun R hR => hR.elim, compat := fun x => x.elim },
    fun R hR => hR.elim, fun x => x.elim⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant

end PresentationFamilyLift

section UnitMonomial

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def unitMonomial {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : Kˣ := ∏ i, e i ^ a i

lemma unitMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  simp [unitMonomial, zpow_add, Finset.prod_mul_distrib]

lemma unitMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a - b) = unitMonomial e a / unitMonomial e b := by
  simp only [unitMonomial, Pi.sub_apply, zpow_sub, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]

lemma unitMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (n : ℕ) : unitMonomial e (n • a) = unitMonomial e a ^ n := by
  simp only [unitMonomial, Pi.smul_apply, nsmul_eq_mul, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_comm, zpow_mul, zpow_natCast]

lemma unitMonomial_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : unitMonomial e (Pi.single i 1) = e i := by
  unfold unitMonomial
  rw [Fintype.prod_eq_single i]
  · simp
  · intro l hl
    simp [hl]

lemma unitMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : unitMonomial e 0 = 1 := by simp [unitMonomial]

lemma exists_sub_of_mem_closure {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {x : Fin r → ℤ}
    (hx : x ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ))) : ∃ a ∈ Q, ∃ b ∈ Q, x = a - b := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, zero_mem _, by simp⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', rfl⟩ := hy
    exact ⟨a + a', add_mem ha ha', b + b', add_mem hb hb', by abel⟩
  | neg x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨b, hb, a, ha, by abel⟩

lemma spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R :=
  (spanIn_subset_radicalIn (subset_radicalIn h)).trans radicalIn_subset

lemma pullback_eq_spanIn_of_dominates (hI : IdealSheafProperties k) (hM : ModelProperties k) {j} {F : TorusVarietyWithBoundary k K j} {W V : BirationalSpace k K} (hW : F.IsNormalizedBlowup W)
    (hVW : IsOpenIn V W) (hVv : IsNormalSeparatedVariety V) {R R₀ : Subalgebra k K} (hR₀ : R₀ ∈ V) (hR : IsLocalSubalgebra R)
    (hd : Dominates R R₀) : pullback F.X F.π R = spanIn R (pullback F.X F.π R₀) := by
  have hov : LiesOver V F.X := fun R' hR' => (hM.var hW).2.2.1.1 R' (hVW.1 hR')
  rw [← hI.pull_pull F.var hVv hov hR ⟨R₀, hR₀, hd⟩]
  exact hI.pull_at hVv hR₀ hR hd

lemma pullback_subset (hI : IdealSheafProperties k) (hM : ModelProperties k) (hV : VarietyProperties k) {j} {F : TorusVarietyWithBoundary k K j} {W V : BirationalSpace k K} (hW : F.IsNormalizedBlowup W)
    (hVW : IsOpenIn V W) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ V) : pullback F.X F.π R₀ ⊆ R₀ := by
  have hWv := (hM.var hW).1
  have hWo : IsOpenIn W W := ⟨subset_rfl, fun R hR => hV.pt hWv hR⟩
  exact (hI.at_pt hWo (hM.var hW).2.2.2.1.1 (hVW.1 hR₀)).1

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant

end UnitMonomial

section UnitMonomialRadical

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma unitMonomial_mem {R₀ : Subalgebra k K} {π₀ : Set K} (C0 : LogCoordinates R₀ π₀) {a : Fin C0.r → ℤ} (ha : a ∈ C0.Q) :
    (unitMonomial C0.e a : K) ∈ R₀ := by
  by_cases h : a = 0
  · subst h
    simp [unitMonomial_zero]
  · have h1 : (unitMonomial C0.e a : K) ∈ spanIn R₀ ({f | ∃ a ∈ C0.Q, a ≠ 0 ∧ f = ((∏ i, C0.e i ^ a i : Kˣ) : K)} ∪ Set.range C0.y) :=
      Submodule.subset_span (Or.inl ⟨a, ha, h, rfl⟩)
    rw [← C0.maxl] at h1
    exact h1.1

lemma subset_radicalIn_unitMonomial {R₀ : Subalgebra k K} {π₀ : Set K} (C0 : LogCoordinates R₀ π₀) (hπ0 : π₀ ⊆ R₀) {a : Fin C0.r → ℤ}
    (ha : a ∈ C0.Q) : π₀ ⊆ radicalIn R₀ {(unitMonomial C0.e a : K)} := by
  obtain ⟨a₀, ha₀, h2, h3⟩ := C0.bdry
  intro f hf
  have h4 : f ∈ radicalIn R₀ π₀ := subset_radicalIn hπ0 hf
  rw [h3] at h4
  refine radicalIn_subset_radicalIn_of_subset ?_ h4
  rintro _ rfl
  obtain ⟨n, hn⟩ := h2 a ha
  refine ⟨unitMonomial_mem C0 ha₀, n, ?_⟩
  change (unitMonomial C0.e a₀ : K) ^ n ∈ spanIn R₀ {(unitMonomial C0.e a : K)}
  have h5 : (unitMonomial C0.e a₀ : K) ^ n = (unitMonomial C0.e (n • a₀ - a) : K) * unitMonomial C0.e a := by
    rw [← Units.val_pow_eq_pow_val, ← unitMonomial_nsmul, ← Units.val_mul, ← unitMonomial_add, sub_add_cancel]
  rw [h5]
  exact Submodule.smul_mem (Submodule.span R₀ {(unitMonomial C0.e a : K)}) (⟨_, unitMonomial_mem C0 hn⟩ : R₀)
    (Submodule.subset_span rfl : (unitMonomial C0.e a : K) ∈ Submodule.span R₀ {(unitMonomial C0.e a : K)})

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant

end UnitMonomialRadical
