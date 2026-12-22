module

public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.CenterSubalgebra
public import Desingularization.LogResolution.ValuationCharts.PositiveLatticeBasis
public import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
public import Mathlib.RingTheory.KrullDimension.Field

@[expose] public section

section ToricRefinement

open IntermediateField Polynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.FrobeniusFiniteness

namespace CongruenceModIdeal
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
def congModIdeal (R R' : Subalgebra k Ω) {ι : Type} [Fintype ι] (z : ι → Ω) (hR : R ≤ R') :
    Subalgebra k Ω where
  carrier := {g | g ∈ R' ∧ ∃ g₀ ∈ R, MemIdealSpan R' z (g - g₀)}
  mul_mem' := by
    rintro a b ⟨ha, a₀, ha₀, hA⟩ ⟨hb, b₀, hb₀, hB⟩
    refine ⟨mul_mem ha hb, a₀ * b₀, mul_mem ha₀ hb₀, ?_⟩
    have : a * b - a₀ * b₀ = a * (b - b₀) + b₀ * (a - a₀) := by ring
    rw [this]; exact (hB.mul_left ha).add (hA.mul_left (hR hb₀))
  add_mem' := by
    rintro a b ⟨ha, a₀, ha₀, hA⟩ ⟨hb, b₀, hb₀, hB⟩
    refine ⟨add_mem ha hb, a₀ + b₀, add_mem ha₀ hb₀, ?_⟩
    have : a + b - (a₀ + b₀) = (a - a₀) + (b - b₀) := by ring
    rw [this]; exact hA.add hB
  algebraMap_mem' c := ⟨R'.algebraMap_mem c, algebraMap k Ω c, R.algebraMap_mem c, by
    rw [sub_self]; exact MemIdealSpan.zero⟩

end CongruenceModIdeal

theorem isCenterOfFiniteType_iff {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}
    (C : ValuationChart w K) (κ : Subfield Ω) : C.IsCenterOfFiniteType κ ↔ ∃ B, IsAffineModel κ w K B ∧ C.R = centerSubalgebra w B :=
  ⟨fun ⟨B, hB, h⟩ => ⟨B, hB, SetLike.coe_injective h⟩, fun ⟨B, hB, h⟩ => ⟨B, hB, by rw [h]; rfl⟩⟩

theorem hasPDegree_sum_numCoords {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime]
    [CharP Ω p] {K : IntermediateField k Ω} (C : ValuationChart w K) : HasPDegree K (C.r + C.c + C.s) := by
  obtain rfl : ringExpChar Ω = p := ringExpChar.eq Ω p
  have := PBasisComponents.hasPDegreeOfUniqueComponents (ringExpChar Ω) k Ω K C.coords (fun j => C.mem_of_mem_centerRing (C.coords_mem j)) C.pb
  simpa [HasPDegree, ValuationChart.CoordinateIndex, add_assoc] using this

theorem existsChartExtSameResidue_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : ExistsChartExtSameResidue k Ω w := by
  have hw := valuation_algebraMap_eq_one_of_ne_zero (w := w) hk p
  obtain rfl : ringExpChar Ω = p := ringExpChar.eq Ω p
  intro l K' C s r' c' x' y' R' hK hR' hs hx hy hz hxy hvi hr hint hdim
  subst hK
  set z : Fin r' ⊕ Fin c' → Ω := Sum.elim x' y' with hzdef
  have hle1 : ∀ f ∈ R', w f ≤ 1 := by
    rw [hR']; exact centerSubalgebra_le_one (sup_adjoin_le_one hw (fun f hf => C.valuation_le_one hf) hs)
  have hCR : C.R ≤ R' := by rw [hR']; exact le_sup_left.trans (le_centerSubalgebra _)
  have hBR : C.R ⊔ Algebra.adjoin k (s : Set Ω) ≤ R' := by rw [hR']; exact le_centerSubalgebra _
  have hz1 : ∀ i, w (z i) < 1 := by rintro (i|j); exacts [(hx i).2, (hy j).2]
  have hI : ∀ f, MemIdealSpan R' z f → w f < 1 := fun f hf => MemIdealSpan.valuation_lt_one hle1 hz1 hf
  have hcong : ∀ g ∈ C.R ⊔ Algebra.adjoin k (s : Set Ω), ∃ g₀ ∈ C.R, MemIdealSpan R' z (g - g₀) := by
    intro g hg
    have : C.R ⊔ Algebra.adjoin k (s : Set Ω) ≤ CongruenceModIdeal.congModIdeal C.R R' z hCR := by
      refine sup_le (fun g hg => ⟨hCR hg, g, hg, by rw [sub_self]; exact MemIdealSpan.zero⟩) ?_
      rw [Algebra.adjoin_le_iff]
      intro a ha
      obtain ⟨a₀, ha₀, h⟩ := hz a (Finset.mem_coe.mp ha)
      exact ⟨hBR ((le_sup_right : Algebra.adjoin k (s : Set Ω) ≤ _) (Algebra.subset_adjoin ha)),
        a₀, ha₀, h⟩
    exact (this hg).2
  have hsmall : ∀ g ∈ C.R ⊔ Algebra.adjoin k (s : Set Ω), w g < 1 → MemIdealSpan R' z g := by
    intro g hg h1
    obtain ⟨g₀, hg₀, hd⟩ := hcong g hg
    have h0 : w g₀ < 1 := by
      have : g₀ = g - (g - g₀) := by ring
      rw [this]; exact Valuation.map_sub_lt _ h1 (hI _ hd)
    have h2 : MemIdealSpan R' z g₀ := MemIdealSpan.trans hCR hxy (C.memIdealSpan_params hg₀ h0)
    have : g = (g - g₀) + g₀ := by ring
    rw [this]; exact hd.add h2
  have hmemR' : ∀ f ∈ R', ∃ g ∈ C.R ⊔ Algebra.adjoin k (s : Set Ω),
      ∃ h ∈ C.R ⊔ Algebra.adjoin k (s : Set Ω), w h = 1 ∧ f = g / h := by
    intro f hf; rw [hR'] at hf; exact hf
  have hden : ∀ f ∈ R', ∃ f₀ ∈ C.R, w (f - f₀) < 1 := by
    intro f hf
    obtain ⟨g, hg, h, hh, h1, rfl⟩ := hmemR' f hf
    obtain ⟨g₀, hg₀, hdg⟩ := hcong g hg
    obtain ⟨h₀, hh₀, hdh⟩ := hcong h hh
    have hh₀1 : w h₀ = 1 := by
      have : h₀ = h - (h - h₀) := by ring
      rw [this, Valuation.map_sub_eq_of_lt_left _ (by rw [h1]; exact hI _ hdh), h1]
    have hh0 : h ≠ 0 := by rintro rfl; simp at h1
    have hh₀0 : h₀ ≠ 0 := by rintro rfl; simp at hh₀1
    refine ⟨g₀ / h₀, by rw [div_eq_mul_inv]; exact mul_mem hg₀ (C.inv_mem hh₀ hh₀1), ?_⟩
    have hnum : MemIdealSpan R' z (h₀ * (g - g₀) - g₀ * (h - h₀)) :=
      (hdg.mul_left (hCR hh₀)).sub (hdh.mul_left (hCR hg₀))
    have e : g / h - g₀ / h₀ = (h₀ * (g - g₀) - g₀ * (h - h₀)) * (h * h₀)⁻¹ := by
      field_simp; ring
    rw [e, map_mul, map_inv₀, map_mul, h1, hh₀1]; simpa using hI _ hnum
  have hmax : ∀ f ∈ R', w f < 1 → MemIdealSpan R' z f := by
    intro f hf h1
    obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hmemR' f hf
    have hg1 : w g < 1 := by rw [map_div₀, hh1, div_one] at h1; exact h1
    have hinv : h⁻¹ ∈ R' := by rw [hR']; exact inv_mem_centerSubalgebra (le_centerSubalgebra _ hh) hh1
    rw [div_eq_mul_inv, mul_comm]; exact (hsmall g hg hg1).mul_left hinv
  have hq0 : ringExpChar Ω ≠ 0 := (Fact.out : (ringExpChar Ω).Prime).ne_zero
  obtain ⟨κ₀, B, hB, hRB⟩ := C.exists_isAffineModel
  have e : R' = centerSubalgebra w (B ⊔ Algebra.adjoin k (s : Set Ω)) := by rw [hR', hRB, centerSubalgebra_sup_centerSubalgebra]
  subst e
  obtain ⟨C', h1, h2, h3⟩ := exists_valuationChart_centerSubalgebra_eq hk (hB.sup_adjoin hw s hs) (W := C.W) hx hy (fun l => hCR (C.W_mem l)) hmax hvi hr
    (fun f hf => by
      obtain ⟨f₀, hf₀, hd⟩ := hden f hf
      obtain ⟨g, hg, hv⟩ := C.res_pb f₀ hf₀
      refine ⟨g, fun I => hCR (hg I), ?_⟩
      have := Valuation.map_add_lt _ hd hv
      rwa [sub_add_sub_cancel] at this)
    (fun g hg hv I => by
      choose g₀ hg₀ hd using fun I => hden (g I) (hg I)
      have h1 : w (∑ I, pMonomial (ringExpChar Ω) C.W I * (g I - g₀ I) ^ ringExpChar Ω) < 1 := by
        refine Valuation.map_sum_lt _ one_ne_zero fun I _ => ?_
        rw [map_mul, map_pow]
        exact mul_lt_one_of_nonneg_of_lt_one_right
          (C.valuation_le_one (Subalgebra.prod_mem _ fun i _ => C.R.pow_mem (C.W_mem i) _)) zero_le (pow_lt_one₀ zero_le (hd I) hq0)
      have h2 := Valuation.map_sub_lt _ hv h1
      simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib, sub_sub_cancel] at h2
      have := Valuation.map_add_lt _ (hd I) (C.res_pind g₀ hg₀ h2 I)
      rwa [sub_add_cancel] at this) hint hdim
  refine ⟨C', h1, h2, h3, fun κ hκ => ?_⟩
  obtain ⟨B', hB', hRB'⟩ := (isCenterOfFiniteType_iff C κ).1 hκ
  exact (isCenterOfFiniteType_iff C' κ).2 ⟨_, hB'.sup_adjoin hw s hs, by rw [h1, hR', hRB', centerSubalgebra_sup_centerSubalgebra]⟩

namespace LaurentMonomials
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
theorem valuation_laurentMonomial (w : Valuation Ω ℝ≥0) {ι : Type} [Fintype ι] (u : ι → Ω) (a : ι → ℤ) :
    w (laurentMonomial u a) = ∏ i, w (u i) ^ a i := by
  simp [laurentMonomial, map_prod, map_zpow₀]

theorem laurentMonomial_div_prod_mem {ι : Type} [Fintype ι] {u : ι → Ω} {R : Subalgebra k Ω} (hu0 : ∀ i, u i ≠ 0)
    (hu : ∀ i, u i ∈ R) {n : ι → ℤ} (hn : ∀ i, 0 < n i) : laurentMonomial u n / ∏ i, u i ∈ R := by
  have h1 : laurentMonomial u (n - 1) * laurentMonomial u 1 = laurentMonomial u n := by rw [← laurentMonomial_add hu0, sub_add_cancel]
  have m1 : laurentMonomial u 1 = ∏ i, u i := by simp [laurentMonomial]
  have hp : ∏ i, u i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hu0 i)
  rw [← h1, m1, mul_div_assoc, div_self hp, mul_one]
  exact laurentMonomial_mem hu (fun i => by simp only [Pi.sub_apply, Pi.one_apply]; linarith [hn i])

theorem exists_laurentMonomial_eq_mul {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → Ω} {R : Subalgebra k Ω}
    (hu0 : ∀ i, u i ≠ 0) (hu : ∀ i, u i ∈ R) {n : ι → ℤ} (hn : ∀ i, 0 < n i) (j : ι) :
    ∃ q ∈ R, laurentMonomial u n = q * u j := by
  refine ⟨laurentMonomial u (n - Pi.single j 1), laurentMonomial_mem hu (fun i => ?_), ?_⟩
  · have := hn i
    by_cases h : i = j
    · subst h; simp; omega
    · simp [h]; omega
  · rw [← laurentMonomial_single (u := u) j, ← laurentMonomial_add hu0, sub_add_cancel]

end LaurentMonomials

theorem exists_basis_laurentMonomial_multiplicativelyIndependent {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) :
    ∀ (ι : Type) [Fintype ι] (u : ι → Ω), (∀ i, u i ≠ 0) → ∀ S : Finset (ι → ℤ), (∀ a ∈ S, w (laurentMonomial u a) < 1) →
    ∃ (r c : ℕ) (b : Module.Basis (Fin r ⊕ Fin c) ℤ (ι → ℤ)), r + c = Fintype.card ι ∧
      Desingularization.MultiplicativelyIndependentValues w (fun j : Fin r => laurentMonomial u (b (.inl j))) ∧ (∀ j, w (laurentMonomial u (b (.inl j))) < 1) ∧
      (∀ l, w (laurentMonomial u (b (.inr l))) = 1) ∧ (∀ a ∈ S, ∀ j, 0 < b.repr a (.inl j)) ∧
      (∀ a, w (laurentMonomial u a) = 1 → ∀ j, b.repr a (.inl j) = 0) ∧
      ∀ a, laurentMonomial u a = laurentMonomial (fun j => laurentMonomial u (b j)) (b.repr a) :=
  Desingularization.LogResolution.LocalUniformizationCharts.existsMonomialBasis_of_existsPositiveLatticeBasis (Desingularization.LogResolution.LocalUniformizationCharts.existsPositiveLatticeBasis_of_perronPositiveBasis Desingularization.LogResolution.LocalUniformizationCharts.perronPositiveBasis)

theorem existsToricRefinement_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : ExistsToricRefinement k Ω w := by
  have hE := existsChartExtSameResidue_of_charP (w := w) p hk
  classical
  intro K C Ψ hΨ
  have hex : ∀ ψ : Ψ, ∃ e ∈ C.R, w e = 1 ∧ ∃ a : Fin C.r → ℤ, (ψ : Ω) = e * laurentMonomial C.x a :=
    fun ψ => hΨ ψ ψ.2
  choose e he he1 a ha using hex
  let S0 : Finset (Fin C.r → ℤ) := Finset.univ.image a ∪
    (Finset.univ ×ˢ Finset.univ).image (fun p : Ψ × Ψ => a p.1 - a p.2) ∪
    Finset.univ.image (fun i => Pi.single i 1)
  let S := S0.filter (fun b => w (laurentMonomial C.x b) < 1)
  obtain ⟨r'', c'', b, hrc, hvi, hlt, hker, hpos, -, hmon⟩ :=
    exists_basis_laurentMonomial_multiplicativelyIndependent w (Fin C.r) C.x C.monomialCoords_ne_zero S (fun a ha => (Finset.mem_filter.mp ha).2)
  have hc0 : c'' = 0 := by
    by_contra hne
    obtain ⟨l⟩ : Nonempty (Fin c'') := ⟨⟨0, Nat.pos_of_ne_zero hne⟩⟩
    exact b.ne_zero (.inr l) (C.valIndep.2 _ (by rw [← LaurentMonomials.valuation_laurentMonomial]; exact hker l))
  subst hc0
  have hr : r'' = C.r := by simpa using hrc
  have hdec : ∀ a', laurentMonomial C.x a' = laurentMonomial (fun j => laurentMonomial C.x (b (.inl j))) (fun j => b.repr a' (.inl j)) := by
    intro a'; rw [hmon a']; simp [laurentMonomial, Fintype.prod_sum_type]
  set x' : Fin r'' → Ω := fun j => laurentMonomial C.x (b (.inl j)) with hx'def
  have hx'0 : ∀ j, x' j ≠ 0 := fun j => laurentMonomial_ne_zero C.monomialCoords_ne_zero _
  have hx'K : ∀ j, x' j ∈ K := fun j =>
    prod_mem (fun i _ => zpow_mem (C.mem_of_mem_centerRing (C.x_mem i).1) _)
  let s : Finset Ω := Finset.univ.image x'
  have hs_coe : (s : Set Ω) = Set.range x' := by simp [s]
  have hKs : K = K ⊔ IntermediateField.adjoin k (s : Set Ω) := by
    refine le_antisymm le_sup_left (sup_le le_rfl ?_)
    rw [IntermediateField.adjoin_le_iff, hs_coe]
    rintro _ ⟨j, rfl⟩; exact hx'K j
  set R' := centerSubalgebra w (C.R ⊔ Algebra.adjoin k (s : Set Ω)) with hR'def
  have hx'R' : ∀ j, x' j ∈ R' := fun j => le_centerSubalgebra _
    ((le_sup_right : Algebra.adjoin k (s : Set Ω) ≤ _) (Algebra.subset_adjoin (by rw [hs_coe]; exact ⟨j, rfl⟩)))
  have hCR' : C.R ≤ R' := le_sup_left.trans (le_centerSubalgebra _)
  have hmemS : ∀ a', a' ∈ S0 → w (laurentMonomial C.x a') < 1 → a' ∈ S := fun a' h1 h2 =>
    Finset.mem_filter.mpr ⟨h1, h2⟩
  have hsing : ∀ i, ∀ j, 0 < b.repr (Pi.single i 1) (.inl j) := fun i => hpos _ (hmemS _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    (by rw [laurentMonomial_single]; exact (C.x_mem i).2))
  obtain ⟨C', hC'R, hC'xy, hC'W, -⟩ := hE K K C s r'' C.c x' C.y R' hKs rfl
    (by intro z hz; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz; exact (hlt j).le)
    (fun j => ⟨hx'R' j, hlt j⟩) (fun j => ⟨hCR' (C.y_mem j).1, (C.y_mem j).2⟩)
    (by
      intro z hz; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨0, zero_mem _, by rw [sub_zero]; exact MemIdealSpan.apply (Sum.inl j)⟩)
    (by
      rintro (i|j)
      · have h0 : 0 < r'' := hr ▸ (Fin.pos i)
        obtain ⟨q, hq, hqe⟩ := LaurentMonomials.exists_laurentMonomial_eq_mul hx'0 hx'R' (hsing i) ⟨0, h0⟩
        have : C.params (.inl i) = q * Sum.elim x' C.y (.inl ⟨0, h0⟩) := by
          simp only [ValuationChart.params, Sum.elim_inl]; rw [← laurentMonomial_single (u := C.x) i, hdec, hqe]
        rw [this]; exact (MemIdealSpan.apply _).mul_left hq
      · exact MemIdealSpan.apply (Sum.inr j))
    hvi (hr.trans C.r_eq) (fun f hf h1 => by
      obtain ⟨G, hG, hc, hv⟩ := C.res_int f hf h1
      exact ⟨G, hG, fun i => hCR' (hc i), hv⟩) (by rw [hr]; exact hasPDegree_sum_numCoords p C)
  have hCRC' : C.R ≤ C'.R := hC'R ▸ hCR'
  have hx'R : ∀ j, x' j ∈ C'.R := fun j => hC'R ▸ hx'R' j
  have hmonC' : ∀ a', C'.IsMonomial (laurentMonomial C.x a') := fun a' =>
    hC'xy.isMonomial_iff.2 ⟨1, one_mem _, map_one _, _, by rw [one_mul, hdec a']⟩
  have hsees : ∀ (e0 : Ω) (a' : Fin C.r → ℤ), e0 ∈ C.R → w e0 = 1 →
      (w (laurentMonomial C.x a') < 1 → a' ∈ S) → C'.IsAdaptedMonomial (e0 * laurentMonomial C.x a') := by
    intro e0 a' he0 he01 hS
    have hw' : w (e0 * laurentMonomial C.x a') = w (laurentMonomial C.x a') := by rw [map_mul, he01, one_mul]
    have hm : C'.IsMonomial (e0 * laurentMonomial C.x a') := (C'.isMonomial_of_valuation_eq_one (hCRC' he0) he01).mul (hmonC' a')
    refine ⟨hm, fun h1 => ?_, fun h1 => ?_⟩
    · rcases h1.lt_or_eq with h | h
      · rw [hw'] at h
        exact mul_mem (hCRC' he0) (by rw [hdec a']; exact laurentMonomial_mem hx'R (fun j => (hpos a' (hS h) j).le))
      · exact hm.mem_centerRing_of_valuation_eq_one h
    · rw [hw'] at h1
      rw [hC'xy.isMultipleOfFullMonomial_iff, mul_div_assoc]
      exact mul_mem (hCRC' he0) (by rw [hdec a']; exact LaurentMonomials.laurentMonomial_div_prod_mem hx'0 hx'R (hpos a' (hS h1)))
  obtain ⟨hr', hc', hxe, hye⟩ := hC'xy
  suffices H : C.IsDominatedBy C' ∧ (∀ ψ ∈ Ψ, C'.IsAdaptedMonomial ψ) ∧ (∀ ψ ∈ Ψ, ∀ φ ∈ Ψ, C'.IsAdaptedMonomial (ψ / φ)) ∧ (∀ i, ∃ a, C'.x i = laurentMonomial C.x a) ∧
      C'.HasParams C'.x C.y ∧ C'.HasResidueCoords C.W ∧ C'.R = centerSubalgebra w (C.R ⊔ Algebra.adjoin k (Set.range C'.x)) from
    ⟨C', H.1, H.2.1, fun ψ hψ φ hφ hle => (H.2.2.1 ψ hψ φ hφ).2.1 (by
      rw [map_div₀]; exact div_le_one_of_le₀ hle zero_le), H.2.2⟩
  refine ⟨⟨?_, fun i => ?_⟩, fun ψ hψ => ?_, fun ψ hψ φ hφ => ?_, fun i => ⟨b (.inl (Fin.cast hr' i)), hxe i⟩,
    ⟨rfl, hc', fun i => rfl, hye⟩, hC'W, ?_⟩
  · obtain ⟨D, hAD, hD⟩ := C'.exists_subalgebra_hasMonomialDenIn C.R
    refine C'.hasMonomialDenominators_of_eq_centerSubalgebra hC'R hCRC' (fun g hg => (hD g).1 ?_)
    refine (sup_le hAD ?_ : C.R ⊔ Algebra.adjoin k (s : Set Ω) ≤ D) hg
    rw [Algebra.adjoin_le_iff, hs_coe]
    rintro _ ⟨j, rfl⟩
    refine (hD _).2 ⟨laurentMonomial C.x (fun i => max (-(b (.inl j) i)) 0), laurentMonomial_mem (fun i => (C.x_mem i).1)
      (fun i => le_max_right _ _), hmonC' _, ?_⟩
    rw [hx'def]; dsimp only; rw [← laurentMonomial_add C.monomialCoords_ne_zero]
    exact laurentMonomial_mem (fun i => (C.x_mem i).1) (fun i => by simp only [Pi.add_apply]; omega)
  · rw [← laurentMonomial_single (u := C.x) i]; exact hmonC' _
  · have := hsees (e ⟨ψ, hψ⟩) (a ⟨ψ, hψ⟩) (he _) (he1 _) (fun h => hmemS _
      (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨⟨ψ, hψ⟩, Finset.mem_univ _, rfl⟩))) h)
    rwa [← ha ⟨ψ, hψ⟩] at this
  · have he0 : e ⟨ψ, hψ⟩ * (e ⟨φ, hφ⟩)⁻¹ ∈ C.R := mul_mem (he _) (C.inv_mem (he _) (he1 _))
    have he01 : w (e ⟨ψ, hψ⟩ * (e ⟨φ, hφ⟩)⁻¹) = 1 := by rw [map_mul, map_inv₀, he1, he1, inv_one, mul_one]
    have := hsees _ (a ⟨ψ, hψ⟩ - a ⟨φ, hφ⟩) he0 he01 (fun h => hmemS _
      (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(⟨ψ, hψ⟩, ⟨φ, hφ⟩), Finset.mem_univ _, rfl⟩))) h)
    have hq : ψ / φ = e ⟨ψ, hψ⟩ * (e ⟨φ, hφ⟩)⁻¹ * laurentMonomial C.x (a ⟨ψ, hψ⟩ - a ⟨φ, hφ⟩) := by
      rw [sub_eq_add_neg, laurentMonomial_add C.monomialCoords_ne_zero, laurentMonomial_neg]
      conv_lhs => rw [show ψ = ((⟨ψ, hψ⟩ : Ψ) : Ω) from rfl, ha, show φ = ((⟨φ, hφ⟩ : Ψ) : Ω) from rfl, ha]
      rw [div_eq_mul_inv, mul_inv]; ring
    rw [hq]; exact this
  · rw [hC'R, hR'def, hs_coe]
    congr 3
    ext z; constructor
    · rintro ⟨j, rfl⟩; exact ⟨Fin.cast hr'.symm j, by rw [hxe]; simp⟩
    · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hr' i, (hxe i).symm⟩

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts

end ToricRefinement

section ChartsOfAffineModels

open IntermediateField Polynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.FrobeniusFiniteness

theorem hasPDegree_of_ringEquiv {p : ℕ} {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) {n : ℕ} (h : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p R n) :
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p S n := by
  obtain ⟨t, ht⟩ := h
  have key : ∀ a : (Fin n → Fin p) → R, e (∑ I, pMonomial p t I * a I ^ p) = ∑ I, pMonomial p (e ∘ t) I * e (a I) ^ p := by
    intro a; simp [pMonomial]
  refine ⟨e ∘ t, fun f => ?_⟩
  obtain ⟨a, ha, hu⟩ := ht (e.symm f)
  refine ⟨fun I => e (a I), by show f = _; rw [← key, ← ha, e.apply_symm_apply], fun b hb => ?_⟩
  have := hu (fun I => e.symm (b I)) (e.injective (by rw [key]; simpa using hb))
  funext I; rw [← this]; simp

theorem isFrobeniusFinite_of_surjective {p : ℕ} [Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S] [CharP R p] [CharP S p] (φ : R →+* S)
    (hφ : Function.Surjective φ) (h : IsFrobeniusFinite p R) : IsFrobeniusFinite p S := by
  have h1 : (φ.comp (frobenius R p)).Finite := (RingHom.Finite.of_surjective φ hφ).comp h
  have h2 : φ.comp (frobenius R p) = (frobenius S p).comp φ := by ext x; simp [frobenius_def]
  rw [h2] at h1
  exact RingHom.Finite.of_comp_finite h1

theorem existsChartOfAffine_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : ExistsChartOfAffine k Ω w := by
  obtain rfl : ringExpChar Ω = p := ringExpChar.eq Ω p
  classical
  intro κ K B r c x y hB hx hy hmax hvi hr hint hdim
  have := isLocalRing_centerSubalgebra hB.2.1
  have := charP_subalgebra (centerSubalgebra w B)
  have := isNoetherianRing_centerSubalgebra hk hB
  have hm : ∀ f : centerSubalgebra w B, f ∈ IsLocalRing.maximalIdeal (centerSubalgebra w B) ↔ w (f : Ω) < 1 := fun f => mem_nonunits_centerSubalgebra_iff hB.2.1 f
  let z : Fin r ⊕ Fin c → centerSubalgebra w B := fun i => ⟨Sum.elim x y i, by rcases i with i | j; exacts [(hx i).1, (hy j).1]⟩
  have hspan : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal (centerSubalgebra w B) := by
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
      refine (hm _).2 ?_
      rcases i with i | j; exacts [(hx i).2, (hy j).2]
    · intro f hf
      exact (memIdealSpan_iff_mem_span (fun i => (z i).2) f).1 (hmax f f.2 ((hm f).1 hf))
  have hreg : IsRegularLocalRing (centerSubalgebra w B) := by
    refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
    rw [hdim, ← hspan]
    have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := centerSubalgebra w B) (Set.finite_range z)
    have h2 : (Set.range z).ncard ≤ r + c := by
      simpa using Set.ncard_image_le (f := z) (s := Set.univ)
    exact_mod_cast h1.trans h2
  have : CharP (IsLocalRing.ResidueField (centerSubalgebra w B)) (ringExpChar Ω) :=
    CharP.of_ringHom_of_ne_zero (IsLocalRing.residue (centerSubalgebra w B)) _ (Fact.out : (ringExpChar Ω).Prime).ne_zero
  have hF := isFrobeniusFinite_centerSubalgebra_of_isAffineModel hk hB
  obtain ⟨m, tk, htk⟩ := (PBasisComponents.hasUniquePDegreeOfFrobeniusFinite (ringExpChar Ω) _
    (isFrobeniusFinite_of_surjective (IsLocalRing.residue (centerSubalgebra w B)) IsLocalRing.residue_surjective hF)).1
  choose W hW using fun l => IsLocalRing.residue_surjective (R := centerSubalgebra w B) (tk l)
  have hRK : ∀ f ∈ centerSubalgebra w B, f ∈ K := fun f hf => centerSubalgebra_le_toSubalgebra hB.le_toSubalgebra hf
  have hD : HasPDegree K (r + c + m) := by
    have h1 := ResiduePIndependence.pDegreeFractionRingRegularLocal (p := ringExpChar Ω) (centerSubalgebra w B) hreg hF (r + c) m hdim ⟨tk, htk⟩
    letI : Algebra (centerSubalgebra w B) K := (Subalgebra.inclusion (T := K.toSubalgebra) hRK).toRingHom.toAlgebra
    have hc : ∀ f : centerSubalgebra w B, ((algebraMap (centerSubalgebra w B) K f : K) : Ω) = f := fun _ => rfl
    have : FaithfulSMul (centerSubalgebra w B) K := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h =>
      Subtype.ext (by rw [← hc, h, hc])
    have : IsFractionRing (centerSubalgebra w B) K := IsFractionRing.of_field _ _ fun f => by
      obtain ⟨g, hg, h, hh, e⟩ := (hB.2.2 f).1 f.2
      exact ⟨⟨g, le_centerSubalgebra B hg⟩, ⟨h, le_centerSubalgebra B hh⟩, Subtype.ext (by rw [IntermediateField.coe_div, hc, hc]; exact e)⟩
    exact hasPDegree_of_ringEquiv (FractionRing.algEquiv (centerSubalgebra w B) K).toRingEquiv h1
  have hres : ∀ a : (Fin m → Fin (ringExpChar Ω)) → centerSubalgebra w B,
      IsLocalRing.residue _ (∑ I, pMonomial (ringExpChar Ω) W I * a I ^ ringExpChar Ω) =
        ∑ I, pMonomial (ringExpChar Ω) tk I * IsLocalRing.residue _ (a I) ^ ringExpChar Ω := by
    intro a; simp [pMonomial, hW]
  obtain ⟨C, h1, h2, -⟩ := exists_valuationChart_centerSubalgebra_eq hk hB (W := fun l => W l) hx hy (fun l => (W l).2) hmax hvi hr
    (fun f hf => by
      obtain ⟨b, hb, -⟩ := htk (IsLocalRing.residue _ ⟨f, hf⟩)
      choose a ha using fun I => IsLocalRing.residue_surjective (R := centerSubalgebra w B) (b I)
      refine ⟨fun I => a I, fun I => (a I).2, ?_⟩
      rw [← coe_sum_pMonomial_mul_pow]
      refine (hm (⟨f, hf⟩ - _)).1 ((IsLocalRing.residue_eq_zero_iff _).1 ?_)
      rw [map_sub, hres, hb]; simp [ha])
    (fun g hg hv I => by
      have h0 := (IsLocalRing.residue_eq_zero_iff _).2 ((hm (∑ I, pMonomial (ringExpChar Ω) W I *
        (⟨g I, hg I⟩ : centerSubalgebra w B) ^ ringExpChar Ω)).2 (by rw [coe_sum_pMonomial_mul_pow]; exact hv))
      rw [hres] at h0
      exact (hm ⟨g I, hg I⟩).1 ((IsLocalRing.residue_eq_zero_iff _).1 (PBasisComponents.isPIndependent_of_isPBasis _ htk _ h0 I))) hint hD
  exact ⟨C, (isCenterOfFiniteType_iff C κ).2 ⟨B, hB, h1⟩, h1, h2⟩

section
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isDominatedBy_of_isMonomial_denominators {K : IntermediateField k Ω} (C₁ C : ValuationChart w K) {B₁ A : Subalgebra k Ω} (t : Finset Ω)
    (hR₁ : C₁.R = centerSubalgebra w B₁) (hA : A = B₁ ⊔ Algebra.adjoin k (t : Set Ω)) (hCA : C.HasMonomialDenominators A)
    (hfr : ∀ g ∈ t, ∃ a ∈ B₁, ∃ b ∈ B₁, (b ≠ 0 → C.IsMonomial b) ∧ g = a / b)
    (hx : ∀ i, C.IsMonomial (C₁.x i)) : C₁.IsDominatedBy C := by
  have hB₁R : B₁ ≤ C₁.R := hR₁ ▸ le_centerSubalgebra B₁
  have hB₁C : B₁ ≤ C.R := (hA ▸ (le_sup_left : B₁ ≤ B₁ ⊔ Algebra.adjoin k (t : Set Ω))).trans hCA.1
  have h1 : C₁.R ≤ C.R := by
    rw [hR₁, ← C.centerSubalgebra_centerRing]; exact centerSubalgebra_mono hB₁C
  obtain ⟨D, hD0, hD⟩ := C.exists_subalgebra_hasMonomialDenIn C₁.R
  have hAD : A ≤ D := by
    rw [hA]
    refine sup_le (fun g hg => hD0 (hB₁R hg)) (Algebra.adjoin_le fun g hg => (hD g).2 ?_)
    obtain ⟨a, ha, b, hb, hbm, rfl⟩ := hfr g hg
    by_cases hb0 : b = 0
    · rw [hb0, div_zero]; exact ValuationChart.HasMonomialDenIn.of_mem C₁.R.zero_mem
    · exact ValuationChart.HasMonomialDenIn.div (ValuationChart.HasMonomialDenIn.of_mem (hB₁R ha)) (ValuationChart.HasMonomialDenIn.of_mem (hB₁R hb)) (hbm hb0)
  exact ⟨ValuationChart.HasMonomialDenominators.of_hasMonomialDenIn hCA h1 fun g hg => (hD g).1 (hAD hg), hx⟩

theorem rationalRank_restrict_eq_zero {K : IntermediateField k Ω} (htr : ∀ f ∈ K, f ≠ 0 → w f = 1) :
    Desingularization.rationalRank (Desingularization.restrict w K) = 0 := by
  refine Nat.eq_zero_of_le_zero (csSup_le' ?_)
  rintro m ⟨x, hx⟩
  by_contra hm
  have hm' : 0 < m := Nat.pos_of_ne_zero (by omega)
  set i : Fin m := ⟨0, hm'⟩
  have h1 : Desingularization.restrict w K (x i) = 1 := by
    simp only [Desingularization.restrict, Valuation.comap_apply]
    exact htr _ (x i).2 (fun h => hx.1 i (Subtype.ext h))
  have := hx.2 (Pi.single i 1) (by
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp [h1])
  simpa using congrFun this i

end

theorem localUniformizationIffMonomialCharts_of_chartGroundedOfDenOverOrLE {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (hDG : ChartGroundedOfDenOverOrLE k Ω w) : LocalUniformizationIffMonomialCharts k Ω w := by
  have hw := valuation_algebraMap_eq_one_of_ne_zero (w := w) hk p
  have hT := existsToricRefinement_of_charP (w := w) p hk
  classical
  intro κ K
  refine ⟨fun A₀ hA₀ H => ?_, fun hE C₁ C₂ hG₁ hG₂ => ?_⟩
  · intro A hA Ψ hΨ
    obtain ⟨t₀, ht₀⟩ := hA₀.exists_finset_eq_adjoin_union
    obtain ⟨t, ht⟩ := hA.exists_finset_eq_adjoin_union
    have htA : ∀ g ∈ t, g ∈ A := fun g hg => ht ▸ Algebra.subset_adjoin (Or.inr hg)
    have hAK : A ≤ K.toSubalgebra := hA.le_toSubalgebra
    have hfr : ∀ g ∈ t₀, ∃ a ∈ A, ∃ b ∈ A, g = a / b := fun g hg =>
      (hA.2.2 g).1 (hA₀.le_toSubalgebra (ht₀ ▸ Algebra.subset_adjoin (Or.inr hg)))
    choose! fa hfa fb hfb hg using hfr
    set Ψ' : Finset Ω := (Ψ ∪ t₀.image fb ∪ t).filter (· ≠ 0) with hΨ'def
    have hΨ' : ∀ ψ ∈ Ψ', ψ ∈ K ∧ ψ ≠ 0 := by
      intro ψ hψ
      rw [hΨ'def, Finset.mem_filter, Finset.mem_union, Finset.mem_union, Finset.mem_image] at hψ
      refine ⟨?_, hψ.2⟩
      rcases hψ.1 with (h | ⟨g, hg, rfl⟩) | h
      · exact (hΨ ψ h).1
      · exact hAK (hfb g hg)
      · exact hAK (htA _ h)
    have hmem : ∀ ψ, ψ ≠ 0 → (ψ ∈ Ψ ∨ (∃ g ∈ t₀, fb g = ψ) ∨ ψ ∈ t) → ψ ∈ Ψ' := by
      intro ψ h0 h
      rw [hΨ'def, Finset.mem_filter, Finset.mem_union, Finset.mem_union, Finset.mem_image]
      refine ⟨?_, h0⟩
      rcases h with h | h | h
      exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]
    obtain ⟨C, hCA₀, hCm⟩ := H Ψ' hΨ'
    obtain ⟨C', hLE, hS, -⟩ := hT K C Ψ' hCm
    suffices hd : C'.HasMonomialDenominators A from ⟨C', (hDG κ K C').1 A hA hd, hd, fun ψ hψ => hS ψ (hmem ψ (hΨ ψ hψ).2 (Or.inl hψ))⟩
    have hAR : A ≤ C'.R := by
      rw [ht]
      refine Algebra.adjoin_le fun g hg => ?_
      rcases hg with hg | hg
      · exact hLE.centerRing_le (hCA₀.1 (hA₀.ground_subset g hg))
      by_cases h0 : g = 0
      · rw [h0]; exact C'.R.zero_mem
      · exact (hS g (hmem g h0 (Or.inr (Or.inr hg)))).2.1 (hA.2.1 g (htA g hg))
    obtain ⟨D, hD0, hD⟩ := C'.exists_subalgebra_hasMonomialDenIn A
    have hA₀D : A₀ ≤ D := by
      rw [ht₀]
      refine Algebra.adjoin_le fun g hg' => (hD g).2 ?_
      rcases hg' with hg' | hg'
      · exact ValuationChart.HasMonomialDenIn.of_mem (hA.ground_subset g hg')
      rw [hg g hg']
      by_cases hb0 : fb g = 0
      · rw [hb0, div_zero]; exact ValuationChart.HasMonomialDenIn.of_mem A.zero_mem
      · exact ValuationChart.HasMonomialDenIn.div (ValuationChart.HasMonomialDenIn.of_mem (hfa g hg')) (ValuationChart.HasMonomialDenIn.of_mem (hfb g hg'))
          (hS _ (hmem _ hb0 (Or.inr (Or.inl ⟨g, hg', rfl⟩)))).1
    exact ValuationChart.HasMonomialDenominators.of_hasMonomialDenIn (hCA₀.of_isDominatedBy hLE) hAR fun g hg => (hD g).1 (hA₀D hg)
  · obtain ⟨B₁, hB₁, hR₁⟩ := (isCenterOfFiniteType_iff C₁ κ).1 hG₁
    obtain ⟨B₂, hB₂, hR₂⟩ := (isCenterOfFiniteType_iff C₂ κ).1 hG₂
    obtain ⟨t₁, ht₁⟩ := hB₁.exists_finset_eq_adjoin_union
    obtain ⟨t₂, ht₂⟩ := hB₂.exists_finset_eq_adjoin_union
    have hsup : ∀ {B B' : Subalgebra k Ω} {t : Finset Ω}, (∀ c ∈ κ, c ∈ B) → B' = Algebra.adjoin k ((κ : Set Ω) ∪ ↑t) →
        B ⊔ B' = B ⊔ Algebra.adjoin k (t : Set Ω) := by
      intro B B' t h1 h2
      rw [h2, Algebra.adjoin_union, ← sup_assoc, sup_eq_left.2 (Algebra.adjoin_le h1 : Algebra.adjoin k (κ : Set Ω) ≤ B)]
    have hAK : B₁ ⊔ B₂ ≤ K.toSubalgebra := sup_le hB₁.le_toSubalgebra hB₂.le_toSubalgebra
    have hA : IsAffineModel κ w K (B₁ ⊔ B₂) := by
      refine ⟨⟨fun c hc => (le_sup_left : B₁ ≤ _) (hB₁.ground_subset c hc), hB₁.1.2.1, t₁ ∪ t₂, by
        rw [hsup hB₁.ground_subset ht₂, ht₁, ← Algebra.adjoin_union, Finset.coe_union, Set.union_assoc]⟩, fun f hf => (sup_le (c := AdjoinFractions.integerSubalgebra hw) (fun g hg => hB₁.2.1 g hg)
        (fun g hg => hB₂.2.1 g hg)) hf, fun f => ⟨fun hf => ?_, ?_⟩⟩
      · obtain ⟨g, hg, h, hh, rfl⟩ := (hB₁.2.2 f).1 hf
        exact ⟨g, (le_sup_left : B₁ ≤ _) hg, h, (le_sup_left : B₁ ≤ _) hh, rfl⟩
      · rintro ⟨g, hg, h, hh, rfl⟩
        exact div_mem (hAK hg) (hAK hh)
    have f₁ : ∀ g ∈ t₂, ∃ a ∈ B₁, ∃ b ∈ B₁, g = a / b := fun g hg =>
      (hB₁.2.2 g).1 (hB₂.le_toSubalgebra (ht₂ ▸ Algebra.subset_adjoin (Or.inr hg)))
    have f₂ : ∀ g ∈ t₁, ∃ a ∈ B₂, ∃ b ∈ B₂, g = a / b := fun g hg =>
      (hB₂.2.2 g).1 (hB₁.le_toSubalgebra (ht₁ ▸ Algebra.subset_adjoin (Or.inr hg)))
    choose! a₁ ha₁ b₁ hb₁ he₁ using f₁
    choose! a₂ ha₂ b₂ hb₂ he₂ using f₂
    set Ψ : Finset Ω := (Finset.univ.image C₁.x ∪ Finset.univ.image C₂.x ∪ t₂.image b₁ ∪ t₁.image b₂).filter
      (· ≠ 0) with hΨdef
    have hmem : ∀ ψ, ψ ≠ 0 → ((∃ i, C₁.x i = ψ) ∨ (∃ i, C₂.x i = ψ) ∨ (∃ g ∈ t₂, b₁ g = ψ) ∨
        (∃ g ∈ t₁, b₂ g = ψ)) → ψ ∈ Ψ := by
      intro ψ h0 h
      simp only [hΨdef, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨?_, h0⟩
      rcases h with h | h | h | h
      exacts [Or.inl (Or.inl (Or.inl h)), Or.inl (Or.inl (Or.inr h)), Or.inl (Or.inr h), Or.inr h]
    have hΨ : ∀ ψ ∈ Ψ, ψ ∈ K ∧ ψ ≠ 0 := by
      intro ψ hψ
      simp only [hΨdef, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and] at hψ
      refine ⟨?_, hψ.2⟩
      rcases hψ.1 with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨g, hg, rfl⟩) | ⟨g, hg, rfl⟩
      · exact C₁.mem_of_mem_centerRing (C₁.x_mem i).1
      · exact C₂.mem_of_mem_centerRing (C₂.x_mem i).1
      · exact hB₁.le_toSubalgebra (hb₁ g hg)
      · exact hB₂.le_toSubalgebra (hb₂ g hg)
    obtain ⟨C, hCG, hCA, hCS⟩ := hE (B₁ ⊔ B₂) hA Ψ hΨ
    refine ⟨C, hCG, isDominatedBy_of_isMonomial_denominators C₁ C t₂ hR₁ (hsup hB₁.ground_subset ht₂) hCA (fun g hg => ⟨a₁ g, ha₁ g hg, b₁ g, hb₁ g hg,
        fun h0 => (hCS _ (hmem _ h0 (Or.inr (Or.inr (Or.inl ⟨g, hg, rfl⟩))))).1, he₁ g hg⟩)
        (fun i => (hCS _ (hmem _ (C₁.monomialCoords_ne_zero i) (Or.inl ⟨i, rfl⟩))).1),
      isDominatedBy_of_isMonomial_denominators C₂ C t₁ hR₂ (by rw [sup_comm]; exact hsup hB₂.ground_subset ht₁) hCA (fun g hg => ⟨a₂ g, ha₂ g hg, b₂ g, hb₂ g hg,
        fun h0 => (hCS _ (hmem _ h0 (Or.inr (Or.inr (Or.inr ⟨g, hg, rfl⟩))))).1, he₂ g hg⟩)
        (fun i => (hCS _ (hmem _ (C₂.monomialCoords_ne_zero i) (Or.inr (Or.inl ⟨i, rfl⟩)))).1)⟩

theorem localUniformizationOfTrivialValuation_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : LocalUniformizationOfTrivialValuation k Ω w := by
  intro κ K _ htr A hAff Ψ hΨ
  have hAK : A ≤ K.toSubalgebra := hAff.le_toSubalgebra
  have hctr : ∀ f, f ∈ centerSubalgebra w A ↔ f ∈ K := by
    intro f; constructor
    · rintro ⟨g, hg, h, hh, -, rfl⟩; exact div_mem (hAK hg) (hAK hh)
    · intro hf
      obtain ⟨g, hg, h, hh, rfl⟩ := (hAff.2.2 f).1 hf
      by_cases h0 : h = 0
      · rw [h0, div_zero]; exact zero_mem _
      · exact ⟨g, hg, h, hh, htr h (hAK hh) h0, rfl⟩
  have hr0 := rationalRank_restrict_eq_zero (w := w) htr
  have hmax : ∀ f ∈ centerSubalgebra w A, w f < 1 →
      MemIdealSpan (centerSubalgebra w A) (Sum.elim (Fin.elim0 : Fin 0 → Ω) (Fin.elim0 : Fin 0 → Ω)) f := by
    intro f hf h1
    by_cases h0 : f = 0
    · rw [h0]; exact MemIdealSpan.zero
    · exact absurd (htr f ((hctr f).1 hf) h0) (ne_of_lt h1)
  have hdim : ringKrullDim (centerSubalgebra w A) = (0 + 0 : ℕ) := by
    have hF : IsField (centerSubalgebra w A) := ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha =>
      ((isUnit_centerSubalgebra_iff hAff.2.1 a).2 (htr _ ((hctr _).1 a.2) fun h => ha (Subtype.ext h))).exists_right_inv⟩
    exact ringKrullDim_eq_zero_of_isField hF
  obtain ⟨C, hG, hCR, -⟩ := existsChartOfAffine_of_charP p hk κ K A 0 0 Fin.elim0 Fin.elim0 hAff (fun i => i.elim0) (fun j => j.elim0)
    hmax ⟨fun i => i.elim0, fun _ _ => funext fun i => i.elim0⟩ hr0.symm
    (fun f hf _ => ⟨X - C f, monic_X_sub_C f, fun i => by
      rw [coeff_sub, coeff_X, coeff_C]
      refine sub_mem ?_ ?_ <;> split_ifs
      exacts [one_mem _, zero_mem _, (hctr f).2 hf, zero_mem _], by simp⟩) hdim
  refine ⟨C, hG, ⟨hCR ▸ le_centerSubalgebra A, ?_⟩, fun ψ hψ => ?_⟩
  · intro f hf
    rw [hCR] at hf
    obtain ⟨g, hg, h, hh, h1, rfl⟩ := hf
    have h0 : h ≠ 0 := fun h0 => by simp [h0] at h1
    refine ⟨h, hh, C.isMonomial_of_valuation_eq_one (hCR ▸ le_centerSubalgebra A hh) h1, ?_⟩
    rw [div_mul_cancel₀ _ h0]; exact hg
  · obtain ⟨hψK, hψ0⟩ := hΨ ψ hψ
    have h1 := htr ψ hψK hψ0
    have hR : ψ ∈ C.R := hCR ▸ (hctr ψ).2 hψK
    exact ⟨C.isMonomial_of_valuation_eq_one hR h1, fun _ => hR, fun h => absurd h1 (ne_of_lt h)⟩

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts

end ChartsOfAffineModels
