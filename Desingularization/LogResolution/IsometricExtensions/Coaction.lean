module

public import Desingularization.LogResolution.IsometricExtensions.HullOfGenerators
public import Desingularization.LogResolution.UniformizationStates.TriangularFrames
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

section LowerBandMatrix

universe u
namespace Desingularization.LogResolution.FiberSystems.UnipotentInvariants

open Submodule

theorem exists_strictMono_linearIndependent_subfamily {κ V : Type*} [Field κ] [AddCommGroup V] [Module κ V] :
    ∀ (N : ℕ) (a : Fin N → V), ∃ (n : ℕ) (e : Fin n → Fin N), StrictMono e ∧
      LinearIndependent κ (a ∘ e) ∧ ∀ s, a s ∈ span κ ((a ∘ e) '' {i | e i ≤ s}) := by
  intro N
  induction N with
  | zero => intro a; exact ⟨0, Fin.elim0, fun i => i.elim0, linearIndependent_empty_type, fun s => s.elim0⟩
  | succ N ih =>
    intro a
    obtain ⟨n, e', he', hli, hsp⟩ := ih (Fin.init a)
    by_cases hl : a (Fin.last N) ∈ span κ (Set.range (Fin.init a ∘ e'))
    · refine ⟨n, Fin.castSucc ∘ e', Fin.strictMono_castSucc.comp he', hli, ?_⟩
      intro s
      cases s using Fin.lastCases with
      | last =>
        refine span_mono ?_ hl
        rintro _ ⟨i, rfl⟩
        exact ⟨i, Fin.le_last _, rfl⟩
      | cast s =>
        refine span_mono ?_ (hsp s)
        rintro _ ⟨i, hi, rfl⟩
        exact ⟨i, by simpa using hi, rfl⟩
    · refine ⟨n + 1, Fin.snoc (Fin.castSucc ∘ e') (Fin.last N), ?_, ?_, ?_⟩
      · intro i j hij
        cases j using Fin.lastCases with
        | last =>
          cases i using Fin.lastCases with
          | last => exact absurd hij (lt_irrefl _)
          | cast i => simp [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_lt_last]
        | cast j =>
          cases i using Fin.lastCases with
          | last => exact absurd hij (not_lt.2 (Fin.le_last _))
          | cast i =>
            simp only [Fin.snoc_castSucc, Function.comp_apply, Fin.castSucc_lt_castSucc_iff]
            exact he' (Fin.castSucc_lt_castSucc_iff.1 hij)
      · rw [Fin.comp_snoc]
        exact (linearIndependent_finSnoc).2 ⟨hli, hl⟩
      · intro s
        cases s using Fin.lastCases with
        | last =>
          refine subset_span ⟨Fin.last n, by simp [Fin.snoc_last], by simp [Fin.snoc_last]⟩
        | cast s =>
          refine span_mono ?_ (hsp s)
          rintro _ ⟨i, hi, rfl⟩
          refine ⟨Fin.castSucc i, ?_, ?_⟩
          · simpa [Fin.snoc_castSucc] using hi
          · simp [Fin.snoc_castSucc, Fin.init]

section
variable {R : Type*} [CommRing R] {n : ℕ}

def IsLowerBand (d : ℕ) (X : Matrix (Fin n) (Fin n) R) : Prop := ∀ i j : Fin n, (i : ℕ) < j + d → X i j = 0

theorem isLowerBand_mul {d e : ℕ} {X Y : Matrix (Fin n) (Fin n) R} (hX : IsLowerBand d X) (hY : IsLowerBand e Y) :
    IsLowerBand (d + e) (X * Y) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : (i : ℕ) < k + d
  · rw [hX i k hk, zero_mul]
  · rw [hY k j (by omega), mul_zero]

theorem isLowerBand_sub {d : ℕ} {X Y : Matrix (Fin n) (Fin n) R} (hX : IsLowerBand d X) (hY : IsLowerBand d Y) :
    IsLowerBand d (X - Y) := fun i j h => by simp [Matrix.sub_apply, hX i j h, hY i j h]

theorem isLowerBand_add {d : ℕ} {X Y : Matrix (Fin n) (Fin n) R} (hX : IsLowerBand d X) (hY : IsLowerBand d Y) :
    IsLowerBand d (X + Y) := fun i j h => by simp [Matrix.add_apply, hX i j h, hY i j h]

theorem isLowerBand_mono {d d' : ℕ} {X : Matrix (Fin n) (Fin n) R} (h : d' ≤ d) (hX : IsLowerBand d X) :
    IsLowerBand d' X := fun i j hij => hX i j (by omega)

theorem eq_zero_of_isLowerBand {X : Matrix (Fin n) (Fin n) R} (hX : IsLowerBand n X) : X = 0 := by
  ext i j; exact hX i j (by have := i.2; omega)

theorem isLowerUnitriangular_iff_isLowerBand_sub_one {g : Matrix (Fin n) (Fin n) R} : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsLowerUnitriangular g ↔ IsLowerBand 1 (g - 1) := by
  constructor
  · rintro ⟨h1, h2⟩ i j hij
    rcases Nat.lt_or_ge (i : ℕ) j with h | h
    · have hne : i ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h
      simp [Matrix.sub_apply, h2 i j (Fin.lt_def.2 h), Matrix.one_apply_ne hne]
    · have e : i = j := Fin.ext (by omega)
      subst e; simp [Matrix.sub_apply, h1]
  · intro h
    refine ⟨fun a => ?_, fun a l hal => ?_⟩
    · have := h a a (by omega); simpa [Matrix.sub_apply, sub_eq_zero] using this
    · have := h a l (by have := Fin.lt_def.1 hal; omega)
      simpa [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt hal)] using this

theorem isLowerBand_succ_succ_of_commutator {l : ℕ} {X Y E : Matrix (Fin n) (Fin n) R} (hX : IsLowerBand (l + 1) X) (hY : IsLowerBand 1 Y)
    (hE : IsLowerBand 1 E) (h : (1 + X) * (1 + Y) * (1 + E) = (1 + Y) * (1 + X)) : IsLowerBand (l + 2) E := by
  have h2 : E - ((Y * X - X * Y) - (X + Y + X * Y) * E) = (1 + X) * (1 + Y) * (1 + E) - (1 + Y) * (1 + X) := by
    noncomm_ring
  rw [h, sub_self, sub_eq_zero] at h2
  have hD : IsLowerBand (l + 2) (Y * X - X * Y) := isLowerBand_sub
    (by have := isLowerBand_mul hY hX; exact isLowerBand_mono (by omega) this)
    (by have := isLowerBand_mul hX hY; exact isLowerBand_mono (by omega) this)
  have hL : IsLowerBand 1 (X + Y + X * Y) := isLowerBand_add (isLowerBand_add (isLowerBand_mono (by omega) hX) hY)
    (isLowerBand_mono (by omega) (isLowerBand_mul hX hY))
  have key : ∀ k, IsLowerBand (min (k + 1) (l + 2)) E := by
    intro k
    induction k with
    | zero => exact isLowerBand_mono (by omega) hE
    | succ k ih =>
      rw [h2]
      refine isLowerBand_sub (isLowerBand_mono (by omega) hD) ?_
      exact isLowerBand_mono (by omega) (isLowerBand_mul hL ih)
  have := key (l + 1)
  rwa [min_self] at this

end

section
variable {κ A : Type*} [Field κ] [CommRing A] [Algebra κ A] {n : ℕ} {b : Fin n → A}

theorem eq_of_sum_smul_eq_of_linearIndependent (hb : LinearIndependent κ b) {c d : Fin n → κ}
    (h : ∑ j, c j • b j = ∑ j, d j • b j) : c = d := by
  have := (Fintype.linearIndependent_iff.1 hb) (c - d) (by simp [sub_smul, Finset.sum_sub_distrib, h])
  funext j; exact sub_eq_zero.1 (this j)

open Classical in
noncomputable def matrixOnSpan (hb : LinearIndependent κ b) (g : A ≃ₐ[κ] A) : Matrix (Fin n) (Fin n) κ :=
  fun i j => if h : g (b i) ∈ span κ (Set.range b) then hb.repr ⟨g (b i), h⟩ j else 0

theorem apply_eq_sum_matrixOnSpan_smul (hb : LinearIndependent κ b) (g : A ≃ₐ[κ] A)
    (hg : ∀ i, g (b i) ∈ span κ (Set.range b)) (i : Fin n) : g (b i) = ∑ j, matrixOnSpan hb g i j • b j := by
  have := hb.linearCombination_repr ⟨g (b i), hg i⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at this
  simp only [matrixOnSpan, dif_pos (hg i)]
  exact this.symm

theorem matrixOnSpan_eq (hb : LinearIndependent κ b) (g : A ≃ₐ[κ] A) (c : Matrix (Fin n) (Fin n) κ)
    (h : ∀ i, g (b i) = ∑ j, c i j • b j) : matrixOnSpan hb g = c := by
  have hg : ∀ i, g (b i) ∈ span κ (Set.range b) := fun i => by
    rw [h i]; exact sum_mem fun j _ => smul_mem _ _ (subset_span ⟨j, rfl⟩)
  ext i j
  exact congrFun (eq_of_sum_smul_eq_of_linearIndependent hb ((apply_eq_sum_matrixOnSpan_smul hb g hg i).symm.trans (h i))) j

theorem matrixOnSpan_one (hb : LinearIndependent κ b) : matrixOnSpan hb 1 = 1 :=
  matrixOnSpan_eq hb 1 1 fun i => by simp [Matrix.one_apply]

theorem matrixOnSpan_mul (hb : LinearIndependent κ b) (g h : A ≃ₐ[κ] A)
    (hg : ∀ i, g (b i) ∈ span κ (Set.range b)) (hh : ∀ i, h (b i) ∈ span κ (Set.range b)) :
    matrixOnSpan hb (g * h) = matrixOnSpan hb h * matrixOnSpan hb g := by
  refine matrixOnSpan_eq hb _ _ fun i => ?_
  rw [AlgEquiv.mul_apply, apply_eq_sum_matrixOnSpan_smul hb h hh i, map_sum]
  simp only [map_smul, apply_eq_sum_matrixOnSpan_smul hb g hg, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem matrixOnSpan_injective (hb : LinearIndependent κ b) (hgen : Algebra.adjoin κ (Set.range b) = ⊤)
    {g h : A ≃ₐ[κ] A} (hg : ∀ i, g (b i) ∈ span κ (Set.range b))
    (hh : ∀ i, h (b i) ∈ span κ (Set.range b)) (e : matrixOnSpan hb g = matrixOnSpan hb h) : g = h := by
  apply AlgEquiv.coe_toAlgHom_injective
  refine AlgHom.ext_of_adjoin_eq_top hgen ?_
  rintro _ ⟨i, rfl⟩
  simp only [AlgEquiv.coe_toAlgHom]
  rw [apply_eq_sum_matrixOnSpan_smul hb g hg, apply_eq_sum_matrixOnSpan_smul hb h hh, e]

theorem isLowerBand_matrixOnSpan_sub_one (hb : LinearIndependent κ b) (g : A ≃ₐ[κ] A)
    (hΓ : ∀ i, g (b i) - b i ∈ span κ (b '' {j | j < i})) : IsLowerBand 1 (matrixOnSpan hb g - 1) := by
  have := fun i => (Finsupp.mem_span_image_iff_linearCombination κ).1 (hΓ i)
  choose l hl hsum using this
  have e : matrixOnSpan hb g = fun i j => (1 : Matrix (Fin n) (Fin n) κ) i j + l i j := by
    refine matrixOnSpan_eq hb g _ fun i => ?_
    rw [← sub_add_cancel (g (b i)) (b i), ← hsum i, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ _ (by simp)]
    simp [add_smul, Finset.sum_add_distrib, Matrix.one_apply, add_comm]
  intro i j hij
  have h0 : l i j = 0 := (Finsupp.mem_supported' κ _).1 (hl i) j (by
    simp only [Set.mem_setOf_eq, not_lt]; exact Fin.le_def.2 (by omega))
  rw [e]
  show (1 : Matrix (Fin n) (Fin n) κ) i j + l i j - (1 : Matrix (Fin n) (Fin n) κ) i j = 0
  rw [h0]; ring

theorem apply_mem_span_of_sub_mem_span_lt (hb : LinearIndependent κ b) (g : A ≃ₐ[κ] A)
    (hΓ : ∀ i, g (b i) - b i ∈ span κ (b '' {j | j < i})) (i : Fin n) :
    g (b i) ∈ span κ (Set.range b) := by
  rw [← sub_add_cancel (g (b i)) (b i)]
  exact add_mem (span_mono (Set.image_subset_range _ _) (hΓ i)) (subset_span ⟨i, rfl⟩)

end

end Desingularization.LogResolution.FiberSystems.UnipotentInvariants

end LowerBandMatrix

section DepthFiltration

namespace Desingularization.LogResolution.FiberSystems.UnipotentInvariants

open Submodule

section
variable {κ A : Type*} [Field κ] [CommRing A] [Algebra κ A] {n : ℕ} {b : Fin n → A}
  (hb : LinearIndependent κ b) (Γ : Subgroup (A ≃ₐ[κ] A))

def PreservesFlag (b : Fin n → A) (Γ : Subgroup (A ≃ₐ[κ] A)) : Prop :=
  ∀ g ∈ Γ, ∀ i, g (b i) - b i ∈ span κ (b '' {j | j < i})

def depthFiltration (l : ℕ) : Set (A ≃ₐ[κ] A) := {g | g ∈ Γ ∧ IsLowerBand (l + 1) (matrixOnSpan hb g - 1)}

variable {hb Γ}

theorem mem_depthFiltration_zero (hΓ : PreservesFlag b Γ) {g : A ≃ₐ[κ] A} (hg : g ∈ Γ) : g ∈ depthFiltration hb Γ 0 :=
  ⟨hg, isLowerBand_matrixOnSpan_sub_one hb g (hΓ g hg)⟩

theorem eq_one_of_mem_depthFiltration (hgen : Algebra.adjoin κ (Set.range b) = ⊤) (hΓ : PreservesFlag b Γ) {g : A ≃ₐ[κ] A}
    {l : ℕ} (hl : n ≤ l + 1) (hg : g ∈ depthFiltration hb Γ l) : g = 1 := by
  have h0 := eq_zero_of_isLowerBand (isLowerBand_mono hl hg.2)
  refine matrixOnSpan_injective hb hgen (apply_mem_span_of_sub_mem_span_lt hb g (hΓ g hg.1)) (fun i => by rw [AlgEquiv.one_apply]; exact subset_span ⟨i, rfl⟩) ?_
  rw [matrixOnSpan_one, ← sub_eq_zero, h0]

theorem commutator_mem_depthFiltration_succ (hΓ : PreservesFlag b Γ) {x c : A ≃ₐ[κ] A} {l : ℕ} (hx : x ∈ depthFiltration hb Γ l) (hc : c ∈ Γ) :
    x * c * x⁻¹ * c⁻¹ ∈ depthFiltration hb Γ (l + 1) := by
  set g := x * c * x⁻¹ * c⁻¹ with hgdef
  have hgΓ : g ∈ Γ := Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hx.1 hc) (Γ.inv_mem hx.1)) (Γ.inv_mem hc)
  refine ⟨hgΓ, ?_⟩
  have P : ∀ h ∈ Γ, ∀ i, h (b i) ∈ span κ (Set.range b) := fun h hh => apply_mem_span_of_sub_mem_span_lt hb h (hΓ h hh)
  have e1 : g * c * x = x * c := by rw [hgdef]; group
  have e2 : matrixOnSpan hb (g * c * x) = matrixOnSpan hb x * matrixOnSpan hb c * matrixOnSpan hb g := by
    rw [matrixOnSpan_mul hb _ _ (P _ (Γ.mul_mem hgΓ hc)) (P _ hx.1), matrixOnSpan_mul hb _ _ (P _ hgΓ) (P _ hc), mul_assoc]
  have e3 : matrixOnSpan hb (x * c) = matrixOnSpan hb c * matrixOnSpan hb x := matrixOnSpan_mul hb _ _ (P _ hx.1) (P _ hc)
  rw [e1, e3] at e2
  have := isLowerBand_succ_succ_of_commutator (X := matrixOnSpan hb x - 1) (Y := matrixOnSpan hb c - 1) (E := matrixOnSpan hb g - 1) hx.2
    (isLowerBand_matrixOnSpan_sub_one hb c (hΓ c hc)) (isLowerBand_matrixOnSpan_sub_one hb g (hΓ g hgΓ)) (by simp only [add_sub_cancel]; exact e2.symm)
  exact this

end

section
variable {κ A : Type*} [Field κ] [CommRing A] [Algebra κ A] {n : ℕ} {b : Fin n → A}
  {Γ : Subgroup (A ≃ₐ[κ] A)}

theorem commute_of_mem_span {z : Matrix (Fin n) (Fin n) κ} {B : Set (Matrix (Fin n) (Fin n) κ)}
    (h : ∀ β ∈ B, z * β = β * z) {M : Matrix (Fin n) (Fin n) κ} (hM : M ∈ span κ B) :
    z * M = M * z := by
  induction hM using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy]
  | smul a x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul, hx]

theorem infinite_center_of_preservesFlag (hb : LinearIndependent κ b) (hgen : Algebra.adjoin κ (Set.range b) = ⊤) (hΓ : PreservesFlag b Γ)
    (hinf : (Γ : Set (A ≃ₐ[κ] A)).Infinite) :
    {z | z ∈ Γ ∧ ∀ g ∈ Γ, g * z = z * g}.Infinite := by
  classical
  have P : ∀ h ∈ Γ, ∀ i, h (b i) ∈ span κ (Set.range b) := fun h hh => apply_mem_span_of_sub_mem_span_lt hb h (hΓ h hh)
  have hex : ∃ l, (depthFiltration hb Γ (l + 1)).Finite := ⟨n, (Set.finite_singleton (1 : A ≃ₐ[κ] A)).subset
      fun g hg => eq_one_of_mem_depthFiltration hgen hΓ (by omega) hg⟩
  have hfin : (depthFiltration hb Γ (Nat.find hex + 1)).Finite := Nat.find_spec hex
  have hinfl : (depthFiltration hb Γ (Nat.find hex)).Infinite := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]; exact hinf.mono fun g hg => mem_depthFiltration_zero hΓ hg
    · intro hf
      have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      apply this; rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega]; exact hf
  set l := Nat.find hex
  obtain ⟨B, hBS, hBsp, hBli⟩ := exists_linearIndependent κ (matrixOnSpan hb '' (Γ : Set (A ≃ₐ[κ] A)))
  have : Finite B := hBli.finite
  have hc : ∀ β : B, ∃ c ∈ Γ, matrixOnSpan hb c = β := fun β => by
    obtain ⟨c, hc, e⟩ := hBS β.2; exact ⟨c, hc, e⟩
  choose c hcΓ hcm using hc
  let f : (A ≃ₐ[κ] A) → (B → A ≃ₐ[κ] A) := fun x β => x * c β * x⁻¹ * (c β)⁻¹
  let T := Set.pi Set.univ (fun _ : B => depthFiltration hb Γ (l + 1))
  have hT : T.Finite := Set.Finite.pi fun _ => hfin
  have hmaps : ∀ x ∈ depthFiltration hb Γ l, f x ∈ T := fun x hx β _ => commutator_mem_depthFiltration_succ hΓ hx (hcΓ β)
  have hpig : ∃ y ∈ T, (depthFiltration hb Γ l ∩ f ⁻¹' {y}).Infinite := by
    by_contra hcon
    push_neg at hcon
    apply hinfl
    refine (hT.biUnion fun y hy => hcon y hy).subset ?_
    intro x hx
    exact Set.mem_biUnion (hmaps x hx) ⟨hx, rfl⟩
  obtain ⟨y, -, hF⟩ := hpig
  obtain ⟨y₀, hy₀⟩ := hF.nonempty
  refine (hF.image (f := fun x => y₀⁻¹ * x) fun a _ b _ h => mul_left_cancel h).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  have hzΓ : y₀⁻¹ * x ∈ Γ := Γ.mul_mem (Γ.inv_mem hy₀.1.1) hx.1.1
  refine ⟨hzΓ, fun g hg => ?_⟩
  have hcomm : ∀ β, (y₀⁻¹ * x) * c β = c β * (y₀⁻¹ * x) := by
    intro β
    have h : x * c β * x⁻¹ * (c β)⁻¹ = y₀ * c β * y₀⁻¹ * (c β)⁻¹ :=
      congrFun ((Set.mem_singleton_iff.1 hx.2).trans (Set.mem_singleton_iff.1 hy₀.2).symm) β
    calc y₀⁻¹ * x * c β = y₀⁻¹ * (x * c β * x⁻¹ * (c β)⁻¹) * c β * x := by group
      _ = y₀⁻¹ * (y₀ * c β * y₀⁻¹ * (c β)⁻¹) * c β * x := by rw [h]
      _ = c β * (y₀⁻¹ * x) := by group
  set z := y₀⁻¹ * x
  have hmB : ∀ β ∈ B, matrixOnSpan hb z * β = β * matrixOnSpan hb z := by
    intro β hβ
    have e := congrArg (matrixOnSpan hb) (hcomm ⟨β, hβ⟩)
    rw [matrixOnSpan_mul hb _ _ (P _ hzΓ) (P _ (hcΓ _)), matrixOnSpan_mul hb _ _ (P _ (hcΓ _)) (P _ hzΓ), hcm] at e
    exact e.symm
  have hg' : matrixOnSpan hb g ∈ span κ B := by rw [hBsp]; exact subset_span ⟨g, hg, rfl⟩
  refine matrixOnSpan_injective hb hgen (P _ (Γ.mul_mem hg hzΓ)) (P _ (Γ.mul_mem hzΓ hg)) ?_
  rw [matrixOnSpan_mul hb _ _ (P _ hg) (P _ hzΓ), matrixOnSpan_mul hb _ _ (P _ hzΓ) (P _ hg)]
  exact commute_of_mem_span hmB hg'

end

end Desingularization.LogResolution.FiberSystems.UnipotentInvariants

end DepthFiltration

section PolynomialEvalVanishing

namespace Desingularization.LogResolution.FiberSystems.UnipotentInvariants

open Polynomial

section
variable {κ A : Type*} [Field κ] [CommRing A] [Algebra κ A]

theorem map_mul_algebraMap (l : Module.Dual κ A) (c : A) (r : κ) : l (c * algebraMap κ A r) = l c * r := by
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem eval_sum_monomial_map_coeff {σ : Type*} [Fintype σ] (l : Module.Dual κ A) (Q : MvPolynomial σ A) (z : σ → κ) :
    MvPolynomial.eval z (∑ d ∈ Q.support, MvPolynomial.monomial d (l (Q.coeff d))) =
      l (MvPolynomial.eval (fun i => algebraMap κ A (z i)) Q) := by
  rw [map_sum]
  conv_rhs => rw [MvPolynomial.eval_eq, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod]
  simp only [← map_pow, ← map_prod]
  rw [map_mul_algebraMap]

theorem eq_zero_of_eval_algebraMap_eq_zero [Infinite κ] (P : A[X]) (h : ∀ t : κ, P.eval (algebraMap κ A t) = 0) :
    P = 0 := by
  ext j
  rw [coeff_zero]
  apply (Module.forall_dual_apply_eq_zero_iff κ _).1
  intro l
  set Pl : κ[X] := ∑ i ∈ Finset.range (P.natDegree + 1), monomial i (l (P.coeff i)) with hPl
  have h0 : Pl = 0 := by
    refine Polynomial.funext fun t => ?_
    have ht := congrArg l (h t)
    rw [eval_eq_sum_range, map_sum, map_zero] at ht
    rw [hPl, eval_finsetSum, eval_zero, ← ht]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_monomial, ← map_pow, map_mul_algebraMap]
  by_cases hj : j ≤ P.natDegree
  · have := congrArg (AddMonoidAlgebra.coeff · j) h0
    simp only [hPl, finsetSum_coeff, coeff_monomial_apply, coeff_zero] at this
    rw [Finset.sum_eq_single j (fun b _ hb => if_neg hb) (fun hn => absurd (Finset.mem_range.2 (by omega)) hn),
      if_pos rfl] at this
    exact this
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

theorem eq_zero_of_eval_eval_eq_zero [Infinite κ] (P : κ[X][X])
    (h : ∀ s t : κ, (P.map (evalRingHom t)).eval s = 0) : P = 0 := by
  apply Polynomial.ext
  intro n
  rw [coeff_zero]
  refine Polynomial.funext fun t => ?_
  have h1 : P.map (evalRingHom t) = 0 := Polynomial.funext fun s => by simpa using h s t
  have := congrArg (AddMonoidAlgebra.coeff · n) h1
  simpa [coeff_map] using this

theorem coeff_coeff_comp_X_add_C_X (p : A[X]) (n l : ℕ) :
    (((p.map C).comp (X + C X)).coeff n).coeff l = ((l + n).choose l : A) * p.coeff (l + n) := by
  have hm : hasseDeriv n (p.map C) = (hasseDeriv n p).map C := by
    apply Polynomial.ext
    intro m
    rw [hasseDeriv_coeff, coeff_map, coeff_map, hasseDeriv_coeff, map_mul, map_natCast]
  rw [← taylor_apply, taylor_coeff, hm, eval_map, eval₂_C_X, hasseDeriv_coeff, Nat.choose_symm_add]

end

end Desingularization.LogResolution.FiberSystems.UnipotentInvariants

end PolynomialEvalVanishing

section GenericMatrixSubst

universe u
namespace Desingularization.LogResolution.FiberSystems.UnipotentInvariants

open Polynomial

section
variable {κ A : Type*} [Field κ] [CommRing A] [Algebra κ A] {n : ℕ} {b : Fin n → A}

noncomputable def genericMatrixSubst (b : Fin n → A) : MvPolynomial (Fin n) κ →ₐ[κ] MvPolynomial (Fin n × Fin n) A :=
  MvPolynomial.aeval fun i => ∑ j, MvPolynomial.X (i, j) * MvPolynomial.C (b j)

theorem eval_genericMatrixSubst (M : Matrix (Fin n) (Fin n) κ) (F : MvPolynomial (Fin n) κ) :
    MvPolynomial.eval (fun z => algebraMap κ A (M z.1 z.2)) (genericMatrixSubst b F) =
      MvPolynomial.aeval (fun i => ∑ j, M i j • b j) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [genericMatrixSubst]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul]
    rw [hp]
    congr 1
    simp [genericMatrixSubst, Algebra.smul_def]

theorem aeval_sum_smul_eq_zero_of_mem_zariskiClosure (hb : LinearIndependent κ b) (Mon : Set (Matrix (Fin n) (Fin n) κ))
    (hMon : ∀ M ∈ Mon, ∃ g : A ≃ₐ[κ] A, (∀ i, g (b i) ∈ Submodule.span κ (Set.range b)) ∧ matrixOnSpan hb g = M)
    (γt : Matrix (Fin n) (Fin n) κ)
    (hZ : ∀ f : MvPolynomial (Fin n × Fin n) κ, (∀ M ∈ Mon, MvPolynomial.eval (fun z => M z.1 z.2) f = 0) →
      MvPolynomial.eval (fun z => γt z.1 z.2) f = 0)
    (F : MvPolynomial (Fin n) κ) (hF : MvPolynomial.aeval b F = 0) :
    MvPolynomial.aeval (fun i => ∑ j, γt i j • b j) F = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff κ _).1
  intro l
  have h := hZ (∑ d ∈ (genericMatrixSubst b F).support, MvPolynomial.monomial d (l ((genericMatrixSubst b F).coeff d))) (by
    intro M hM
    obtain ⟨g, hg, rfl⟩ := hMon M hM
    rw [eval_sum_monomial_map_coeff, eval_genericMatrixSubst]
    have e : (fun i => ∑ j, matrixOnSpan hb g i j • b j) = fun i => g (b i) :=
      funext fun i => (apply_eq_sum_matrixOnSpan_smul hb g hg i).symm
    rw [e]
    have : MvPolynomial.aeval (fun i => g (b i)) F = (g : A →ₐ[κ] A) (MvPolynomial.aeval b F) := by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
    rw [this, hF, map_zero, map_zero])
  rw [eval_sum_monomial_map_coeff, eval_genericMatrixSubst] at h
  exact h

end

end Desingularization.LogResolution.FiberSystems.UnipotentInvariants

end GenericMatrixSubst

section Coaction

universe u
namespace Desingularization.LogResolution.FiberSystems.UnipotentInvariants

open Polynomial

section
variable {κ A : Type*} [Field κ] [CommRing A] [Algebra κ A] {n : ℕ} {b : Fin n → A}

theorem exists_coaction_of_aeval_eq_zero [Infinite κ] (hgen : Algebra.adjoin κ (Set.range b) = ⊤)
    (γ : Matrix (Fin n) (Fin n) κ[X])
    (hrel : ∀ t : κ, ∀ F : MvPolynomial (Fin n) κ, MvPolynomial.aeval b F = 0 →
      MvPolynomial.aeval (fun i => ∑ j, (γ i j).eval t • b j) F = 0) :
    ∃ γA : A →ₐ[κ] A[X], ∀ i, γA (b i) = ∑ j, C (b j) * (γ i j).map (algebraMap κ A) := by
  let ψ : MvPolynomial (Fin n) κ →ₐ[κ] A[X] :=
    MvPolynomial.aeval fun i => ∑ j, C (b j) * (γ i j).map (algebraMap κ A)
  have hψ : ∀ F ∈ RingHom.ker (MvPolynomial.aeval b : MvPolynomial (Fin n) κ →ₐ[κ] A), ψ F = 0 := by
    intro F hF
    rw [RingHom.mem_ker] at hF
    apply eq_zero_of_eval_algebraMap_eq_zero (κ := κ)
    intro t
    have h1 := congrArg (fun φ => φ F) (MvPolynomial.comp_aeval (R := κ)
      (fun i => ∑ j, C (b j) * (γ i j).map (algebraMap κ A))
      ((Polynomial.aeval (algebraMap κ A t)).restrictScalars κ))
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval] at h1
    have h2 : (fun i => eval (algebraMap κ A t) (∑ j, C (b j) * (γ i j).map (algebraMap κ A))) =
        fun i => ∑ j, (γ i j).eval t • b j := by
      funext i
      simp only [eval_finsetSum, eval_mul, eval_C, eval_map, eval₂_at_apply, Algebra.smul_def]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h2] at h1
    exact h1.trans (hrel t F hF)
  have hsurj : Function.Surjective (MvPolynomial.aeval b : MvPolynomial (Fin n) κ →ₐ[κ] A) := by
    intro x
    have : x ∈ (MvPolynomial.aeval b : MvPolynomial (Fin n) κ →ₐ[κ] A).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval, hgen]; trivial
    exact this
  let e := Ideal.quotientKerAlgEquivOfSurjective hsurj
  refine ⟨(Ideal.Quotient.liftₐ _ ψ hψ).comp e.symm.toAlgHom, fun i => ?_⟩
  have : e.symm (b i) = Ideal.Quotient.mk _ (MvPolynomial.X i) := by
    rw [AlgEquiv.symm_apply_eq]
    simp [e]
  show Ideal.Quotient.liftₐ _ ψ hψ (e.symm (b i)) = _
  rw [this, Ideal.Quotient.liftₐ_apply]
  erw [Ideal.Quotient.lift_mk]
  simp [ψ]

end

section
variable {κ A : Type*} [Field κ] [CommRing A] [Algebra κ A] {n : ℕ} {b : Fin n → A}
  {γ : Matrix (Fin n) (Fin n) κ[X]} {γA : A →ₐ[κ] A[X]}

theorem coeff_apply_eq_sum_coeff_smul (hgb : ∀ i, γA (b i) = ∑ j, C (b j) * (γ i j).map (algebraMap κ A)) (i : Fin n) (m : ℕ) :
    (γA (b i)).coeff m = ∑ k, (γ i k).coeff m • b k := by
  rw [hgb, finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_C_mul, coeff_map, Algebra.smul_def, mul_comm]

theorem coeff_zero_apply_eq_self (hgen : Algebra.adjoin κ (Set.range b) = ⊤)
    (hgb : ∀ i, γA (b i) = ∑ j, C (b j) * (γ i j).map (algebraMap κ A))
    (hγ0 : γ.map (eval 0) = 1) (f : A) : (γA f).coeff 0 = f := by
  have h0 : ∀ i j, (γ i j).coeff 0 = (1 : Matrix (Fin n) (Fin n) κ) i j := fun i j => by
    rw [coeff_zero_eq_eval_zero, ← Matrix.map_apply (f := eval 0), hγ0]
  let ev : A[X] →ₐ[κ] A := (Polynomial.aeval (0 : A)).restrictScalars κ
  have hev : ∀ q : A[X], ev q = q.coeff 0 := fun q => by
    simp [ev, coeff_zero_eq_eval_zero]
  have : ev.comp γA = AlgHom.id κ A := by
    refine AlgHom.ext_of_adjoin_eq_top hgen ?_
    rintro _ ⟨i, rfl⟩
    rw [AlgHom.comp_apply, hev, coeff_apply_eq_sum_coeff_smul hgb]
    simp [h0, Matrix.one_apply]
  have h := congrArg (fun φ => φ f) this
  simpa [hev] using h

theorem exists_pos_coeff_ne_zero_of_ne_one (hb : LinearIndependent κ b)
    (hgb : ∀ i, γA (b i) = ∑ j, C (b j) * (γ i j).map (algebraMap κ A))
    (hγ0 : γ.map (eval 0) = 1) (hγ1 : γ ≠ 1) : ∃ f m, 0 < m ∧ (γA f).coeff m ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  apply hγ1
  have hc : ∀ i j m, 0 < m → (γ i j).coeff m = 0 := by
    intro i j m hm
    have h := hcon (b i) m hm
    rw [coeff_apply_eq_sum_coeff_smul hgb] at h
    have := eq_of_sum_smul_eq_of_linearIndependent hb (c := fun k => (γ i k).coeff m) (d := 0) (by simpa using h)
    exact congrFun this j
  have h0 : ∀ i j, (γ i j).coeff 0 = (1 : Matrix (Fin n) (Fin n) κ) i j := fun i j => by
    rw [coeff_zero_eq_eval_zero, ← Matrix.map_apply (f := eval 0), hγ0]
  ext i j m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [h0]; by_cases e : i = j <;> simp [Matrix.one_apply, e]
  · rw [hc i j m hm]; by_cases e : i = j <;> simp [Matrix.one_apply, e, coeff_one, hm.ne']

theorem coeff_apply_algEquiv_eq_of_commute [Infinite κ] (hb : LinearIndependent κ b) (hgen : Algebra.adjoin κ (Set.range b) = ⊤)
    (hgb : ∀ i, γA (b i) = ∑ j, C (b j) * (γ i j).map (algebraMap κ A))
    (g : A ≃ₐ[κ] A) (hg : ∀ i, g (b i) ∈ Submodule.span κ (Set.range b))
    (hc : ∀ t, γ.map (eval t) * matrixOnSpan hb g = matrixOnSpan hb g * γ.map (eval t)) (f : A) (m : ℕ) :
    (γA (g f)).coeff m = g ((γA f).coeff m) := by
  have hpoly : ∀ i k m, ∑ j, (γ i j).coeff m * matrixOnSpan hb g j k = ∑ j, matrixOnSpan hb g i j * (γ j k).coeff m := by
    intro i k m
    have : ∑ j, γ i j * C (matrixOnSpan hb g j k) = ∑ j, C (matrixOnSpan hb g i j) * γ j k := by
      apply Polynomial.funext (R := κ)
      intro t
      have := congrFun (congrFun (hc t) i) k
      simpa [Matrix.mul_apply, eval_finsetSum] using this
    have := congrArg (AddMonoidAlgebra.coeff · m) this
    simpa [finsetSum_coeff, coeff_mul_C, coeff_C_mul] using this
  have key : γA.comp (g : A →ₐ[κ] A) = (Polynomial.mapAlgHom (g : A →ₐ[κ] A)).comp γA := by
    refine AlgHom.ext_of_adjoin_eq_top hgen ?_
    rintro _ ⟨i, rfl⟩
    ext m
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Polynomial.coe_mapAlgHom, coeff_map]
    have hgx : ∀ x, (g : A →ₐ[κ] A) x = g x := fun _ => rfl
    simp only [AlgEquiv.coe_toAlgHom, AlgHom.coe_toRingHom, RingHom.coe_coe, hgx]
    rw [coeff_apply_eq_sum_coeff_smul hgb, apply_eq_sum_matrixOnSpan_smul hb g hg i, map_sum, finsetSum_coeff, map_sum]
    simp only [map_smul, Polynomial.coeff_smul, coeff_apply_eq_sum_coeff_smul hgb, apply_eq_sum_matrixOnSpan_smul hb g hg, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hpoly]
  have h := congrArg (fun φ => (φ f).coeff m) key
  simpa [coeff_map] using h

end

end Desingularization.LogResolution.FiberSystems.UnipotentInvariants

end Coaction
