module

public import Desingularization.LogResolution.PurelyInseparableApproximation.TateAlgebraMembership

@[expose] public section

section LinearIndepOverSubfield

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations

open Polynomial

section
variable {E : Type u} [Field E]

def LinearIndepOverSubfield (L : Subfield E) {r : ℕ} (f : Fin r → E) : Prop :=
  ∀ a : Fin r → E, (∀ i, a i ∈ L) → ∑ i, a i * f i = 0 → ∀ i, a i = 0

variable {L0 Kc : Subfield E}

lemma exists_nontrivial_relation_of_subfield (hLK : L0 ≤ Kc) {r : ℕ} {β : Type*} [Fintype β] (c : Fin r → β → E)
    (hc : ∀ i b, c i b ∈ L0) (k : Fin r → E) (hk : ∀ i, k i ∈ Kc) (hk0 : ∃ i, k i ≠ 0)
    (hrel : ∀ b, ∑ i, k i * c i b = 0) :
    ∃ a : Fin r → E, (∀ i, a i ∈ L0) ∧ (∃ i, a i ≠ 0) ∧ ∀ b, ∑ i, a i * c i b = 0 := by
  classical
  let V : Submodule L0 E :=
    { carrier := Kc
      add_mem' := Kc.add_mem
      zero_mem' := Kc.zero_mem
      smul_mem' := fun l x hx => by
        rw [Subfield.smul_def, smul_eq_mul]; exact Kc.mul_mem (hLK l.2) hx }
  obtain ⟨i0, hi0⟩ := hk0
  have hv : (⟨k i0, hk i0⟩ : V) ≠ 0 := fun h => hi0 (congrArg Subtype.val h)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual L0 V, ψ ⟨k i0, hk i0⟩ ≠ 0 := by
    by_contra hcon; push Not at hcon
    exact hv ((Module.forall_dual_apply_eq_zero_iff L0 _).1 hcon)
  refine ⟨fun i => (ψ ⟨k i, hk i⟩ : E), fun i => (ψ _).2, ⟨i0, fun h => hψ (Subtype.ext h)⟩,
    fun b => ?_⟩
  have h1 : (∑ i, (⟨c i b, hc i b⟩ : L0) • (⟨k i, hk i⟩ : V)) = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, Subfield.smul_def, smul_eq_mul, Submodule.coe_zero]
    rw [← hrel b]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 := congrArg ψ h1
  rw [map_sum, map_zero] at h2
  simp only [map_smul, smul_eq_mul] at h2
  have h3 : ∑ i, c i b * (ψ ⟨k i, hk i⟩ : E) = 0 := by
    have := congrArg (L0.subtype) h2
    rw [map_sum, map_zero] at this
    simpa using this
  rw [← h3]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma linearIndepOverSubfield_of_repr_of_linearIndep (hLK : L0 ≤ Kc) {n r : ℕ} (φ : Fin n → E) (hφ : LinearIndepOverSubfield Kc φ) (f : Fin r → E)
    (l : Fin r → Fin n → E) (hl : ∀ i b, l i b ∈ L0) (hf : ∀ i, f i = ∑ b, l i b * φ b)
    (hfL : LinearIndepOverSubfield L0 f) : LinearIndepOverSubfield Kc f := by
  classical
  intro k hk hrel
  by_contra hne
  push Not at hne
  have hexp : ∀ a : Fin r → E, ∑ i, a i * f i = ∑ b, (∑ i, a i * l i b) * φ b := fun a => by
    simp only [hf, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
  have hz : ∀ b, ∑ i, k i * l i b = 0 := by
    refine hφ (fun b => ∑ i, k i * l i b)
      (fun b => Kc.sum_mem fun i _ => Kc.mul_mem (hk i) (hLK (hl i b))) ?_
    rw [← hexp]; exact hrel
  obtain ⟨a, ha, ⟨i0, hi0⟩, hza⟩ := exists_nontrivial_relation_of_subfield hLK l hl k hk hne hz
  have := hfL a ha (by rw [hexp]; simp [hza]) i0
  exact hi0 this

lemma linearIndepOverSubfield_pow_of_minpoly_coeff_mem (a : E) (hmin : ∀ i, ((minpoly Kc a).coeff i : E) ∈ L0) (n : ℕ)
    (hL : LinearIndepOverSubfield L0 fun j : Fin n => a ^ (j : ℕ)) : LinearIndepOverSubfield Kc fun j : Fin n => a ^ (j : ℕ) := by
  classical
  intro g hg hrel
  by_contra hne
  push Not at hne
  obtain ⟨j0, hj0⟩ := hne
  let Q : Kc[X] := ∑ j : Fin n, monomial (j : ℕ) (⟨g j, hg j⟩ : Kc)
  have hQc : ∀ j : Fin n, Q.coeff j = ⟨g j, hg j⟩ := fun j => by
    simp only [Q, finsetSum_coeff]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; rw [Polynomial.coeff_monomial_apply, if_neg]; exact fun h => hb (Fin.ext h)
    · simp
  have hQ0 : Q ≠ 0 := by
    intro h; have := hQc j0; rw [h, Polynomial.coeff_zero] at this
    exact hj0 (congrArg Subtype.val this).symm
  have hQa : aeval a Q = 0 := by
    simp only [Q, map_sum, aeval_monomial]
    rw [← hrel]
    exact Finset.sum_congr rfl fun j _ => rfl
  have halg : IsAlgebraic Kc a := ⟨Q, hQ0, hQa⟩
  have hint : IsIntegral Kc a := IsAlgebraic.isIntegral halg
  have hQdeg : Q.natDegree < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd j0.2 (Nat.not_lt_zero _)
    · have : Q.natDegree ≤ n - 1 := natDegree_sum_le_of_forall_le _ _ fun j _ =>
        (natDegree_monomial_le _).trans (by have := j.2; omega)
      omega
  have hdeg : (minpoly Kc a).natDegree < n := by
    have := minpoly.degree_le_of_ne_zero Kc a hQ0 hQa
    have h2 := natDegree_le_natDegree (p := minpoly Kc a) (q := Q) this
    omega
  set D := (minpoly Kc a).natDegree
  have hsum : ∑ j : Fin n, ((minpoly Kc a).coeff j : E) * a ^ (j : ℕ) = 0 := by
    have h1 := aeval_eq_sum_range' hdeg a (p := minpoly Kc a)
    rw [minpoly.aeval] at h1
    rw [Fin.sum_univ_eq_sum_range (fun j => ((minpoly Kc a).coeff j : E) * a ^ j), h1]
    exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def]; rfl
  have := hL (fun j => ((minpoly Kc a).coeff j : E)) (fun j => hmin j) hsum ⟨D, hdeg⟩
  simp only at this
  rw [(minpoly.monic hint).coeff_natDegree] at this
  simp at this

end

end Desingularization.LogResolution.DeckTransformations.TateSubring

end LinearIndepOverSubfield

section SeparablePower

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations

open Polynomial

section
variable {E : Type u} [Field E] {p : ℕ} [hp : Fact p.Prime] [CharP E p] {L0 Kc : Subfield E}
  {A : Subring E}

lemma exists_mul_mem_of_mem_adjoin (hint : ∀ a ∈ A, IsIntegral L0 a)
    (hclear : ∀ l ∈ L0, ∃ g, g ∈ L0 ∧ g ∈ A ∧ g ≠ 0 ∧ g * l ∈ A)
    {n : ℕ} (z : Fin n → E) (hz : ∀ i, z i ∈ A) {x : E}
    (hx : x ∈ IntermediateField.adjoin L0 (Set.range z)) :
    ∃ g, g ∈ L0 ∧ g ∈ A ∧ g ≠ 0 ∧ g * x ∈ A := by
  have halg : ∀ y ∈ Set.range z, IsAlgebraic L0 y := by
    rintro _ ⟨i, rfl⟩
    exact (hint _ (hz i)).isAlgebraic
  have hx' : x ∈ Algebra.adjoin L0 (Set.range z) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg]
    exact hx
  clear hx
  induction hx' using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨1, L0.one_mem, A.one_mem, one_ne_zero, by rw [one_mul]; exact hz i⟩
  | algebraMap l => exact hclear l l.2
  | add x y _ _ hx hy =>
    obtain ⟨g1, h1L, h1A, h10, h1x⟩ := hx
    obtain ⟨g2, h2L, h2A, h20, h2y⟩ := hy
    refine ⟨g1 * g2, L0.mul_mem h1L h2L, A.mul_mem h1A h2A, mul_ne_zero h10 h20, ?_⟩
    have e : g1 * g2 * (x + y) = g2 * (g1 * x) + g1 * (g2 * y) := by ring
    rw [e]
    exact A.add_mem (A.mul_mem h2A h1x) (A.mul_mem h1A h2y)
  | mul x y _ _ hx hy =>
    obtain ⟨g1, h1L, h1A, h10, h1x⟩ := hx
    obtain ⟨g2, h2L, h2A, h20, h2y⟩ := hy
    refine ⟨g1 * g2, L0.mul_mem h1L h2L, A.mul_mem h1A h2A, mul_ne_zero h10 h20, ?_⟩
    have e : g1 * g2 * (x * y) = (g1 * x) * (g2 * y) := by ring
    rw [e]
    exact A.mul_mem h1x h2y

lemma pow_mem_adjoin_pow {n : ℕ} (z : Fin n → E) (hz : ∀ i, IsIntegral L0 (z i)) {x : E}
    (hx : x ∈ IntermediateField.adjoin L0 (Set.range z)) :
    x ^ p ∈ IntermediateField.adjoin L0 (Set.range fun i => z i ^ p) := by
  have halg : ∀ y ∈ Set.range z, IsAlgebraic L0 y := by
    rintro _ ⟨i, rfl⟩
    exact (hz i).isAlgebraic
  have halg' : ∀ y ∈ Set.range (fun i => z i ^ p), IsAlgebraic L0 y := by
    rintro _ ⟨i, rfl⟩
    exact ((hz i).pow p).isAlgebraic
  have hx' : x ∈ Algebra.adjoin L0 (Set.range z) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg]
    exact hx
  suffices h : x ^ p ∈ Algebra.adjoin L0 (Set.range fun i => z i ^ p) by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg'] at h
    exact h
  clear hx
  induction hx' using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  | algebraMap l =>
    rw [← map_pow]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy =>
    rw [add_pow_char]
    exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    rw [mul_pow]
    exact Subalgebra.mul_mem _ hx hy

lemma exists_isSeparable_pow_char_pow {a : E} (ha : IsIntegral L0 a) : ∃ N, IsSeparable L0 (a ^ p ^ N) := by
  have : CharP L0 p := Subfield.charP L0 p
  obtain ⟨N, g, hg, hge⟩ := exists_separable_of_irreducible p (minpoly.irreducible ha)
    hp.out.ne_zero
  refine ⟨N, ?_⟩
  have h0 : aeval (a ^ p ^ N) g = 0 := by
    rw [← expand_aeval, hge, minpoly.aeval]
  exact hg.of_dvd (minpoly.dvd L0 _ h0)

lemma isSeparable_pow_pow_mono {a : E} {N N' : ℕ} (h : IsSeparable L0 (a ^ p ^ N)) (hN : N ≤ N') :
    IsSeparable L0 (a ^ p ^ N') := by
  have hm := (mem_separableClosure_iff (F := L0) (E := E)).2 h
  have e : a ^ p ^ N' = (a ^ p ^ N) ^ p ^ (N' - N) := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hN]
  rw [e]
  exact (mem_separableClosure_iff (F := L0) (E := E)).1 (pow_mem hm _)

end

end Desingularization.LogResolution.DeckTransformations.TateSubring

end SeparablePower

section SubfieldBasisExpansion

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations

open Polynomial

section
variable {E : Type u} [Field E] {p : ℕ} [hp : Fact p.Prime] [CharP E p] {L0 Kc : Subfield E}
  {A : Subring E}

lemma linearIndepOverSubfield_basis (F : IntermediateField L0 E) {n : ℕ} (bF : Module.Basis (Fin n) L0 F) :
    LinearIndepOverSubfield L0 (fun β => (bF β : E)) := by
  intro a ha hs β
  have := (Fintype.linearIndependent_iff.1 bF.linearIndependent) (fun β => ⟨a β, ha β⟩) ?_ β
  · exact congrArg Subtype.val this
  · apply Subtype.ext
    refine Eq.trans ?_ (hs.trans (by simp))
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul, Algebra.smul_def]
    rfl

lemma exists_eq_sum_mul_basis (F : IntermediateField L0 E) {n : ℕ} (bF : Module.Basis (Fin n) L0 F) {x : E}
    (hx : x ∈ F) : ∃ l : Fin n → E, (∀ β, l β ∈ L0) ∧ x = ∑ β, l β * (bF β : E) := by
  refine ⟨fun β => (bF.repr ⟨x, hx⟩ β : E), fun β => (bF.repr _ β).2, ?_⟩
  have h2 := congrArg (fun y : F => (y : E)) (bF.sum_repr ⟨x, hx⟩)
  refine h2.symm.trans ?_
  simp only [IntermediateField.coe_sum, IntermediateField.coe_smul, Algebra.smul_def]
  rfl

omit [CharP E p] in
lemma sum_mul_sum_pow_eq_sum_pow_mul {r n : ℕ} {ι : Type*} [Fintype ι] (M : ι → E) (l : Fin r → Fin n → E)
    (c : Fin r → Fin n → ι → E) (hc : ∀ i β, l i β = ∑ α, M α * c i β α ^ p) [CharP E p]
    (x : Fin r → E) (β : Fin n) :
    ∑ α, M α * (∑ i, x i * c i β α) ^ p = ∑ i, x i ^ p * l i β := by
  simp only [sum_pow_char, mul_pow, hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma sum_mul_pow_eq_sum_sum_pow_mul {r n : ℕ} (f : Fin r → E) (φ : Fin n → E) (l : Fin r → Fin n → E)
    (hl : ∀ i, f i ^ p = ∑ β, l i β * φ β) (x : Fin r → E) :
    (∑ i, x i * f i) ^ p = ∑ β, (∑ i, x i ^ p * l i β) * φ β := by
  simp only [sum_pow_char, mul_pow, hl, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end

end Desingularization.LogResolution.DeckTransformations.TateSubring

end SubfieldBasisExpansion

section SeparablePowerIndependence

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations

open Polynomial

section
variable {E : Type u} [Field E] {p : ℕ} [hp : Fact p.Prime] [CharP E p] {L0 Kc : Subfield E}
  {A : Subring E} {ι : Type*} [Fintype ι] (M : ι → E)

theorem linearIndepOverSubfield_of_adjoin_of_separable_pow (hLK : L0 ≤ Kc)
    (hspan : ∀ l ∈ L0, ∃ c : ι → E, (∀ α, c α ∈ L0) ∧ l = ∑ α, M α * c α ^ p)
    (hind : ∀ κ : ι → E, (∀ α, κ α ∈ Kc) → ∑ α, M α * κ α ^ p = 0 → ∀ α, κ α = 0)
    (hmin : ∀ a ∈ A, ∀ i, ((minpoly Kc a).coeff i : E) ∈ L0)
    (hint : ∀ a ∈ A, IsIntegral L0 a)
    (hclear : ∀ l ∈ L0, ∃ g, g ∈ L0 ∧ g ∈ A ∧ g ≠ 0 ∧ g * l ∈ A) (N : ℕ) :
    ∀ {n : ℕ} (z : Fin n → E), (∀ i, z i ∈ A) → (∀ i, IsSeparable L0 (z i ^ p ^ N)) →
      ∀ {r : ℕ} (f : Fin r → E), (∀ i, f i ∈ IntermediateField.adjoin L0 (Set.range z)) →
        LinearIndepOverSubfield L0 f → LinearIndepOverSubfield Kc f := by
  classical
  induction N with
  | zero =>
    intro n z hz hsep r f hf hfL
    have hzi : ∀ i, IsIntegral L0 (z i) := fun i => hint _ (hz i)
    set F := IntermediateField.adjoin L0 (Set.range z)
    have : FiniteDimensional L0 F :=
      IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact hzi i)
    have : Algebra.IsSeparable L0 F :=
      (IntermediateField.isSeparable_adjoin_iff_isSeparable L0 E).2
        (by rintro _ ⟨i, rfl⟩; simpa using hsep i)
    let pb := Field.powerBasisOfFiniteOfSeparable L0 F
    set α : E := (pb.gen : E) with hα
    have hαF : α ∈ F := pb.gen.2
    obtain ⟨g, hgL, hgA, hg0, hgα⟩ := exists_mul_mem_of_mem_adjoin hint hclear z hz hαF
    have hαli : LinearIndepOverSubfield L0 (fun j : Fin pb.dim => α ^ (j : ℕ)) := by
      have := linearIndepOverSubfield_basis F pb.basis
      simpa [pb.coe_basis, hα] using this
    have haali : LinearIndepOverSubfield L0 (fun j : Fin pb.dim => (g * α) ^ (j : ℕ)) := by
      intro c hc hs j
      have := hαli (fun j => c j * g ^ (j : ℕ))
        (fun j => L0.mul_mem (hc j) (L0.pow_mem hgL _)) (by
          rw [← hs]; exact Finset.sum_congr rfl fun j _ => by simp only [mul_pow]; ring) j
      exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ hg0)
    have haaKc := linearIndepOverSubfield_pow_of_minpoly_coeff_mem (g * α) (hmin _ hgα) pb.dim haali
    choose l hlL hl using fun i => exists_eq_sum_mul_basis F pb.basis (hf i)
    refine linearIndepOverSubfield_of_repr_of_linearIndep hLK _ haaKc f (fun i j => l i j * g⁻¹ ^ (j : ℕ))
      (fun i j => L0.mul_mem (hlL i j) (L0.pow_mem (L0.inv_mem hgL) _)) (fun i => ?_) hfL
    rw [hl i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pb.coe_basis]
    simp only [IntermediateField.coe_pow]
    rw [mul_pow, ← hα]
    have hgj : g⁻¹ ^ (j : ℕ) * g ^ (j : ℕ) = 1 := by rw [← mul_pow, inv_mul_cancel₀ hg0, one_pow]
    linear_combination (-(l i j * α ^ (j : ℕ))) * hgj
  | succ N ih =>
    intro n z hz hsep r f hf hfL
    have hzi : ∀ i, IsIntegral L0 (z i) := fun i => hint _ (hz i)
    set z' : Fin n → E := fun i => z i ^ p with hz'def
    have hz' : ∀ i, z' i ∈ A := fun i => A.pow_mem (hz i) p
    have hsep' : ∀ i, IsSeparable L0 (z' i ^ p ^ N) := fun i => by
      have : z' i ^ p ^ N = z i ^ p ^ (N + 1) := by
        simp only [z']; rw [← pow_mul, pow_succ']
      rw [this]; exact hsep i
    set F' := IntermediateField.adjoin L0 (Set.range z')
    have : FiniteDimensional L0 F' :=
      IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact (hzi i).pow p)
    let bF := Module.finBasis L0 F'
    set φ : Fin (Module.finrank L0 F') → E := fun β => (bF β : E)
    have hφL : LinearIndepOverSubfield L0 φ := linearIndepOverSubfield_basis F' bF
    have hφK : LinearIndepOverSubfield Kc φ := ih z' hz' hsep' φ (fun β => (bF β).2) hφL
    have hfp : ∀ i, f i ^ p ∈ F' := fun i => pow_mem_adjoin_pow z hzi (hf i)
    choose l hlL hl using fun i => exists_eq_sum_mul_basis F' bF (hfp i)
    choose c hcL hc using fun i β => hspan (l i β) (hlL i β)
    intro k hk hrel
    by_contra hne
    push Not at hne
    have h1 : ∀ β, ∑ i, k i ^ p * l i β = 0 := by
      refine hφK (fun β => ∑ i, k i ^ p * l i β)
        (fun β => Kc.sum_mem fun i _ => Kc.mul_mem (Kc.pow_mem (hk i) _) (hLK (hlL i β))) ?_
      rw [← sum_mul_pow_eq_sum_sum_pow_mul f φ l hl k, hrel, zero_pow hp.out.ne_zero]
    have h2 : ∀ β α, ∑ i, k i * c i β α = 0 := by
      intro β
      refine hind (fun α => ∑ i, k i * c i β α)
        (fun α => Kc.sum_mem fun i _ => Kc.mul_mem (hk i) (hLK (hcL i β α))) ?_
      rw [sum_mul_sum_pow_eq_sum_pow_mul M l c hc k β, h1 β]
    obtain ⟨a, haL, ⟨i0, hi0⟩, ha⟩ := exists_nontrivial_relation_of_subfield hLK (fun i (q : Fin (Module.finrank L0 F') × ι) =>
      c i q.1 q.2) (fun i q => hcL i q.1 q.2) k hk hne (fun q => h2 q.1 q.2)
    have h3 : ∀ β, ∑ i, a i ^ p * l i β = 0 := by
      intro β
      rw [← sum_mul_sum_pow_eq_sum_pow_mul M l c hc a β]
      simp [fun α => ha (β, α), zero_pow hp.out.ne_zero]
    have h4 : (∑ i, a i * f i) ^ p = 0 := by
      rw [sum_mul_pow_eq_sum_sum_pow_mul f φ l hl a]; simp [h3]
    have h5 : ∑ i, a i * f i = 0 := (pow_eq_zero_iff hp.out.ne_zero).1 h4
    exact hi0 (hfL a haL h5 i0)

end

end Desingularization.LogResolution.DeckTransformations.TateSubring

end SeparablePowerIndependence
