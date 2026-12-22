module

public import Desingularization.LogResolution.ValuationCharts.EvalAt
public import Desingularization.LogResolution.ValuationCharts.PrimeSubfield
public import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialProperties
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ProductCharts
public import Desingularization.LogResolution.ValuationCharts.TrivialValuationGauss

@[expose] public section

section BoundaryParams

section MonomialProductCharts

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.ProductChart
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization.AdjoinFractions

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}
variable {κg : Subfield Ω}

theorem exists_isDominatedBy_isMonomial_productChartSubalgebra (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (hG : IsGaussTuple w K.val a 1)
    (hE : HasLocalMonomialization κg w K) (C : ValuationChart w K) (hC : C.IsCenterOfFiniteType κg) (Ψ : Finset Ω) (hΨ : ∀ ψ ∈ Ψ, ψ ∈ adjoinRange K a ∧ ψ ≠ 0) :
    ∃ C' : ValuationChart w K, C'.IsCenterOfFiniteType κg ∧ C.IsDominatedBy C' ∧ ∀ ψ ∈ Ψ, (w ψ ≤ 1 → ψ ∈ productChartSubalgebra C' a) ∧
      ∃ u ∈ productChartSubalgebra C' a, w u = 1 ∧ ∃ m : Fin C'.r → ℤ, ψ = u * laurentMonomial C'.x m := by
  classical
  have key : ∀ ψ ∈ Ψ, ∃ P Q : MvPolynomial (Fin N) K, P ≠ 0 ∧ Q ≠ 0 ∧ ψ = evalAt K a P / evalAt K a Q := by
    intro ψ hψ
    obtain ⟨P, Q, hPQ⟩ := exists_eq_evalAt_div_evalAt_of_mem_adjoinRange (hΨ ψ hψ).1
    refine ⟨P, Q, ?_, ?_, hPQ⟩
    · rintro rfl; apply (hΨ ψ hψ).2; rw [hPQ]; simp [evalAt]
    · rintro rfl; apply (hΨ ψ hψ).2; rw [hPQ]; simp [evalAt]
  choose! P Q hP0 hQ0 hPQ using key
  choose! dP hdP hmP using fun ψ (hψ : ψ ∈ Ψ) => exists_coeff_valuation_max (w := w) (P ψ) (hP0 ψ hψ)
  choose! dQ hdQ hmQ using fun ψ (hψ : ψ ∈ Ψ) => exists_coeff_valuation_max (w := w) (Q ψ) (hQ0 ψ hψ)
  let rat : MvPolynomial (Fin N) K → (Fin N →₀ ℕ) → Finset Ω := fun p d0 =>
    p.support.image fun d => ((p.coeff d : K) : Ω) / ((p.coeff d0 : K) : Ω)
  let Ψ' : Finset Ω := Finset.univ.image C.x ∪ Ψ.biUnion fun ψ =>
    rat (P ψ) (dP ψ) ∪ rat (Q ψ) (dQ ψ) ∪ {(((P ψ).coeff (dP ψ) : K) : Ω) / (((Q ψ).coeff (dQ ψ) : K) : Ω)}
  have hrat : ∀ p d0, p.coeff d0 ≠ 0 → ∀ z ∈ rat p d0, z ∈ K ∧ z ≠ 0 := by
    intro p d0 h0 z hz
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hz
    refine ⟨div_mem (p.coeff d).2 (p.coeff d0).2, div_ne_zero ?_ ?_⟩
    · simpa using (MvPolynomial.mem_support_iff).1 hd
    · simpa using h0
  have hΨ' : ∀ z ∈ Ψ', z ∈ K ∧ z ≠ 0 := by
    intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hz
      exact ⟨C.mem_of_mem_centerRing (C.x_mem l).1, C.monomialCoords_ne_zero l⟩
    · obtain ⟨ψ, hψ, hz⟩ := Finset.mem_biUnion.1 hz
      rcases Finset.mem_union.1 hz with hz | hz
      · rcases Finset.mem_union.1 hz with hz | hz
        · exact hrat _ _ (hdP ψ hψ) z hz
        · exact hrat _ _ (hdQ ψ hψ) z hz
      · rw [Finset.mem_singleton.1 hz]
        refine ⟨div_mem (Subtype.prop _) (Subtype.prop _), div_ne_zero ?_ ?_⟩
        · simpa using hdP ψ hψ
        · simpa using hdQ ψ hψ
  obtain ⟨B, hB, hR'⟩ := hC
  have hR : C.R = centerSubalgebra w B := SetLike.coe_injective (hR'.trans (coe_centerSubalgebra (w := w) B).symm)
  obtain ⟨C', hG', hden, hsee⟩ := hE B hB Ψ' hΨ'
  have hRR : C.R ≤ C'.R := by rw [hR, ← C'.centerSubalgebra_centerRing]; exact centerSubalgebra_mono hden.1
  have hLE : C.IsDominatedBy C' := ⟨hden.mono (by rw [hR]; exact le_centerSubalgebra B) hRR,
    fun l => (hsee _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))).1⟩
  refine ⟨C', hG', hLE, fun ψ hψ => ?_⟩
  have hin : ∀ z, z ∈ rat (P ψ) (dP ψ) ∪ rat (Q ψ) (dQ ψ) ∪
      {(((P ψ).coeff (dP ψ) : K) : Ω) / (((Q ψ).coeff (dQ ψ) : K) : Ω)} → C'.IsAdaptedMonomial z :=
    fun z hz => hsee z (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨ψ, hψ, hz⟩))
  obtain ⟨UP, hUP, hUP1, hP⟩ := exists_evalAt_eq_coeff_mul_unit hw hG C' (P ψ) (dP ψ) (hdP ψ hψ) (hmP ψ hψ)
    fun d hd => hin _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd)))
  obtain ⟨UQ, hUQ, hUQ1, hQ⟩ := exists_evalAt_eq_coeff_mul_unit hw hG C' (Q ψ) (dQ ψ) (hdQ ψ hψ) (hmQ ψ hψ)
    fun d hd => hin _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd)))
  have hs := hin _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  set cP : Ω := (((P ψ).coeff (dP ψ) : K) : Ω)
  set cQ : Ω := (((Q ψ).coeff (dQ ψ) : K) : Ω)
  have hUQ0 : UQ ≠ 0 := by intro h; rw [h, map_zero] at hUQ1; exact zero_ne_one hUQ1
  have hcQ0 : cQ ≠ 0 := by simpa [cQ] using hdQ ψ hψ
  have hψe : ψ = cP / cQ * (UP * UQ⁻¹) := by
    rw [hPQ ψ hψ, hP, hQ]; field_simp
  have hUQi : UQ⁻¹ ∈ productChartSubalgebra C' a := inv_mem_centerSubalgebra (sup_adjoin_le_productChartSubalgebra C' hUQ) hUQ1
  have hwψ : w ψ = w (cP / cQ) := by
    rw [hψe, map_mul, map_mul, map_inv₀, hUP1, hUQ1]; simp
  refine ⟨fun h1 => ?_, ?_⟩
  · rw [hψe]
    exact mul_mem (centerRing_le_productChartSubalgebra C' (hs.2.1 (hwψ ▸ h1))) (mul_mem (sup_adjoin_le_productChartSubalgebra C' hUP) hUQi)
  · obtain ⟨e, he, he1, m, hm⟩ := (C'.isMonomial_iff).1 hs.1
    refine ⟨e * (UP * UQ⁻¹), mul_mem (centerRing_le_productChartSubalgebra C' he) (mul_mem (sup_adjoin_le_productChartSubalgebra C' hUP) hUQi), ?_, m, ?_⟩
    · rw [map_mul, map_mul, map_inv₀, he1, hUP1, hUQ1]; simp
    · rw [hψe, hm]; ring

end Desingularization.LogResolution.LocalUniformizationCharts.ProductChart

end MonomialProductCharts

section BoundaryParams

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.ProductChart
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization.AdjoinFractions

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem monomialCoords_injective (C : ValuationChart w K) : Function.Injective C.x := by
  intro i j hij
  by_contra hne
  have hv : ∀ l, w (C.x l) ≠ 0 := fun l => by simpa using C.monomialCoords_ne_zero l
  let b : Fin C.r → ℤ := Pi.single i 1 - Pi.single j 1
  have hb : ∀ l, w (C.x l) ^ b l = (if l = i then w (C.x l) else 1) / (if l = j then w (C.x l) else 1) := by
    intro l
    simp only [b, Pi.sub_apply, Pi.single_apply]
    split_ifs with h1 h2 h2
    · exact absurd (h1.symm.trans h2) hne
    · simp
    · simp [zpow_neg, div_eq_mul_inv]
    · simp
  have h1 : ∏ l, w (C.x l) ^ b l = 1 := by
    rw [Finset.prod_congr rfl (fun l _ => hb l), Finset.prod_div_distrib, Finset.prod_ite_eq',
      Finset.prod_ite_eq']
    simp only [Finset.mem_univ, if_true]
    rw [hij, div_self (hv j)]
  have h2 := congrFun (C.valIndep.2 b h1) i
  simp [b, hne] at h2

def productChartSubring (C : ValuationChart w K) (a : Fin N → Ω) : Subring (adjoinRange K a) :=
  Subring.comap ((adjoinRange K a).val : adjoinRange K a →+* Ω) (productChartSubalgebra C a).toSubring

noncomputable def boundaryParams (C : ValuationChart w K) (a : Fin N → Ω) : Finset (adjoinRange K a) := by
  classical exact Finset.univ.image fun l => (⟨C.x l, mem_adjoinRange_of_mem_productChartSubalgebra C _ (centerRing_le_productChartSubalgebra C (C.x_mem l).1)⟩ : adjoinRange K a)

theorem mem_boundaryParams_iff (C : ValuationChart w K) (x : adjoinRange K a) : x ∈ boundaryParams C a ↔ (x : Ω) ∈ Set.range C.x := by
  classical
  simp only [boundaryParams, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
  constructor
  · rintro ⟨l, rfl⟩; exact ⟨l, rfl⟩
  · rintro ⟨l, hl⟩; exact ⟨l, Subtype.ext hl⟩

theorem exists_prod_boundaryParams_zpow_eq_laurentMonomial (C : ValuationChart w K) (m : Fin C.r → ℤ) :
    ∃ b : adjoinRange K a → ℤ, (((∏ y ∈ boundaryParams C a, y ^ b y : adjoinRange K a)) : Ω) = laurentMonomial C.x m := by
  classical
  let xL : Fin C.r → adjoinRange K a := fun l => ⟨C.x l, mem_adjoinRange_of_mem_productChartSubalgebra C _ (centerRing_le_productChartSubalgebra C (C.x_mem l).1)⟩
  have hinj : Function.Injective xL := fun i j h => monomialCoords_injective C (congrArg Subtype.val h)
  refine ⟨fun y => if h : ∃ l, xL l = y then m h.choose else 0, ?_⟩
  have hX : boundaryParams C a = Finset.univ.image xL := rfl
  rw [hX, Finset.prod_image (fun i _ j _ h => hinj h)]
  have : ∀ l, (if h : ∃ l', xL l' = xL l then m h.choose else 0) = m l := by
    intro l
    have h : ∃ l', xL l' = xL l := ⟨l, rfl⟩
    rw [dif_pos h, hinj h.choose_spec]
  simp only [this]
  rw [laurentMonomial]
  change (adjoinRange K a).val _ = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun l _ => by rw [map_zpow₀]; rfl

theorem exists_unit_mul_prod_boundaryParams_zpow (C : ValuationChart w K) (f : adjoinRange K a) (u₀ : Ω) (hu : u₀ ∈ productChartSubalgebra C a) (hu1 : w u₀ = 1)
    (m : Fin C.r → ℤ) (hf : (f : Ω) = u₀ * laurentMonomial C.x m) :
    ∃ u ∈ productChartSubring C a, Desingularization.restrict w (adjoinRange K a) u = 1 ∧ ∃ b : adjoinRange K a → ℤ, f = u * ∏ y ∈ boundaryParams C a, y ^ b y := by
  obtain ⟨b, hb⟩ := exists_prod_boundaryParams_zpow_eq_laurentMonomial (a := a) C m
  refine ⟨⟨u₀, mem_adjoinRange_of_mem_productChartSubalgebra C _ hu⟩, hu, hu1, b, Subtype.ext ?_⟩
  rw [hf, IntermediateField.coe_mul, hb]

end Desingularization.LogResolution.LocalUniformizationCharts.ProductChart

end BoundaryParams

end BoundaryParams

section AtlasOfCharts

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalUniformizationCharts.ProductChart

theorem exists_mem_subringClosure_comap_of_mem_adjoin {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
    (L : IntermediateField k Ω) (κg : Subfield Ω) (hκ : ∀ c ∈ κg, c ∈ L) (S : Finset Ω) (hS : ∀ z ∈ S, z ∈ L) (s : Finset L)
    (hs : ∀ y : L, (y : Ω) ∈ S → y ∈ s) :
    ∀ g ∈ Algebra.adjoin k ((κg : Set Ω) ∪ S), ∃ g' ∈ Subring.closure ((κg.comap (L.val : L →+* Ω) : Set L) ∪ ↑s),
      (g' : Ω) = g := by
  intro g hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨⟨x, hκ x hx⟩, Subring.subset_closure (Or.inl hx), rfl⟩
    · exact ⟨⟨x, hS x hx⟩, Subring.subset_closure (Or.inr (hs ⟨x, hS x hx⟩ hx)), rfl⟩
  | algebraMap c =>
    exact ⟨algebraMap k L c, Subring.subset_closure (Or.inl ((bot_le : (⊥ : Subfield Ω) ≤ κg) (hk c))), rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨x' + y', add_mem hx' hy', rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨x' * y', mul_mem hx' hy', rfl⟩

theorem finite_frobenius_comap_of_finite {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (L : IntermediateField k Ω) [CharP L p] (κg : Subfield Ω) (hκ : ∀ c ∈ κg, c ∈ L) (hF : (frobenius κg p).Finite) :
    (frobenius (κg.comap (L.val : L →+* Ω)) p).Finite := by
  let e : κg.comap (L.val : L →+* Ω) ≃+* κg :=
    { toFun := fun x => ⟨((x : L) : Ω), x.2⟩
      invFun := fun x => ⟨⟨x, hκ x x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have h : frobenius (κg.comap (L.val : L →+* Ω)) p =
      e.symm.toRingHom.comp ((frobenius κg p).comp e.toRingHom) := by
    ext x
    simp [frobenius_def]
  rw [h]
  exact (RingHom.Finite.of_surjective _ e.symm.surjective).comp
    (hF.comp (RingHom.Finite.of_surjective _ e.surjective))

theorem exists_atlasOfCharts : Desingularization.LogResolution.PushedBall.ExistsAtlasOfCharts.{u} := by
  intro k Ω _ _ κg _ _ _ w K N a hV hE hT hG
  classical
  obtain ⟨p, hp, hc, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  have hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1 := LocalUniformizationCharts.valuation_algebraMap_eq_one p hk
  have hN : ChartIsIntegrallyClosed k Ω w := LocalUniformizationCharts.chartIntegrallyClosed_of_charP p hk
  have ha : ∀ i, w (a i) = 1 := hG.1
  haveI hcL : CharP (adjoinRange K a) p := (RingHom.charP_iff_charP (adjoinRange K a).val.toRingHom p).2 hc
  have hq : ringExpChar (adjoinRange K a) = p :=
    haveI : ExpChar (adjoinRange K a) p := ExpChar.prime hp.out
    ringExpChar.eq _ p
  have hGT : LocalUniformizationCharts.GaussExtensions.IsGaussTuple w K a := ⟨fun i h => by
      have := ha i
      rw [h] at this
      simp at this, fun P d => by
    have h1 := hG.2 P d
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h1
    simp only [ha, one_pow, Finset.prod_const_one, mul_one, MvPolynomial.aeval_def]
    exact h1⟩
  have hTL : LocalUniformizationCharts.IsThick w (adjoinRange K a) := (LocalUniformizationCharts.isThick_iff_isThick_adjoin_of_isGaussTuple p hk hV hGT).1 hT
  have hP : ∀ C : ValuationChart w K, ∃ C' : ValuationChart w (adjoinRange K a), C'.R = productChartSubalgebra C a := fun C => by
    obtain ⟨C', h, -⟩ := LocalUniformizationCharts.existsChartAdjoinGaussUnits (w := w) p hk K C N a ha (fun P d => by simpa using hG.2 P d)
    exact ⟨C', h⟩
  choose PC hPC using hP
  obtain ⟨A₀, hA₀⟩ := hV
  obtain ⟨C₀, hC₀, -⟩ := hE A₀ hA₀ ∅ (by simp)
  have hκL : ∀ c ∈ κg, c ∈ adjoinRange K a := fun c hc =>
    mem_adjoinRange_of_mem_productChartSubalgebra C₀ _ (centerRing_le_productChartSubalgebra C₀ ((exists_finset_generators_productChartSubalgebra (a := a) C₀ hC₀).1 c hc))
  have hTR : ∀ C : ValuationChart w K, ∃ t : Fin (Fintype.card (PC C₀).CoordinateIndex) → adjoinRange K a,
      Desingularization.LogResolution.ThickLocalUniformization.IsThickPBasisRing p (Desingularization.restrict w (adjoinRange K a)) (productChartSubring C a) t := fun C => by
    have h1 : (PC C).r + (PC C).c + (PC C).s = Fintype.card (PC C₀).CoordinateIndex := by
      obtain rfl := LocalUniformizationCharts.LogJacobian.eq_ringExpChar_of_charP (Ω := Ω) p
      rw [← LocalUniformizationCharts.LogJacobian.card_coordinateIndex_eq (PC C) (PC C₀)]
      simp [ValuationChart.CoordinateIndex, add_assoc]
    have h2 := LocalUniformizationCharts.isThickPBasisRing_comap_chartRing p hk (PC C) hTL
    rw [hPC C] at h2
    rw [← h1]
    exact ⟨_, h2⟩
  choose tt htt using hTR
  let 𝒜 : ChartAtlas k (adjoinRange K a) (Desingularization.restrict w (adjoinRange K a)) :=
    { ι := {C : ValuationChart w K // C.IsCenterOfFiniteType κg}
      R := fun C => productChartSubring C.1 a
      X := fun C => boundaryParams C.1 a
      le := fun C C' => C.1.IsDominatedBy C'.1
      gr := κg.comap ((adjoinRange K a).val : adjoinRange K a →+* Ω)
      gr_mem := fun C c hc => centerRing_le_productChartSubalgebra C.1 ((exists_finset_generators_productChartSubalgebra (a := a) C.1 C.2).1 _ hc)
      gr_ffin := by
        rw [hq]
        exact ⟨inferInstance, finite_frobenius_comap_of_finite p _ κg hκL (LocalUniformizationCharts.frobenius_finite_of_isAffineModel hA₀)⟩
      gr_fgr := Desingularization.LogResolution.PushedBall.IsPresentedFunction.isFFiniteSubfield_of_expChar_frobenius_finite p (by
        rw [hq]
        exact ⟨inferInstance, finite_frobenius_comap_of_finite p _ κg hκL (LocalUniformizationCharts.frobenius_finite_of_isAffineModel hA₀)⟩)
      noetherian := fun C => (htt C.1).noeth
      D := Fintype.card (PC C₀).CoordinateIndex
      t := fun C => tt C.1
      t_mem := fun C => (htt C.1).mem
      pb := fun C => by
        rw [hq]
        exact ⟨fun b hb I => congrFun (((htt C.1).pb 0).unique (y₁ := b) (y₂ := fun _ => 0) hb.symm
          (by simp [zero_pow hp.out.ne_zero])) I, (htt C.1).span⟩
      thick := by
        rw [hq]
        exact (htt C₀).thick
      gensG := fun C => by
        obtain ⟨-, S, hS, hgen⟩ := exists_finset_generators_productChartSubalgebra (a := a) C.1 C.2
        have hmap := exists_mem_subringClosure_comap_of_mem_adjoin hk (adjoinRange K a) κg hκL S (fun z hz => mem_adjoinRange_of_mem_productChartSubalgebra C.1 _ (hS hz))
          (S.subtype (· ∈ adjoinRange K a)) (fun y hy => Finset.mem_subtype.2 hy)
        refine ⟨S.subtype (· ∈ adjoinRange K a), fun y hy => hS (Finset.mem_subtype.1 hy), fun f hf => ?_⟩
        obtain ⟨g, hg, h, hh, h1, hfgh⟩ := hgen _ hf
        obtain ⟨g', hg', rfl⟩ := hmap g hg
        obtain ⟨h', hh', rfl⟩ := hmap h hh
        refine ⟨g', hg', h', hh', h1, Subtype.ext ?_⟩
        rw [IntermediateField.coe_div]
        exact hfgh
      le_refl := fun C => ValuationChart.IsDominatedBy.refl C.1
      le_trans := fun _ _ _ h h' => h.trans h'
      k_mem := fun C c => (productChartSubalgebra C.1 a).algebraMap_mem c
      R_le := fun C f hf => (Valuation.mem_integer_iff _ _).2 (valuation_le_one_of_mem_productChartSubalgebra hw ha C.1 _ hf)
      inv_mem := fun C f hf h1 => by
        change ((f⁻¹ : adjoinRange K a) : Ω) ∈ productChartSubalgebra C.1 a
        rw [IntermediateField.coe_inv]
        exact inv_mem_centerSubalgebra hf h1
      normal := fun C => by
        haveI := isIntegrallyClosed_sup_adjoin_of_isGaussTuple C.1 (hN K C.1) hG
        haveI : IsIntegrallyClosed (productChartSubalgebra C.1 a) := isIntegrallyClosed_centerSubalgebra _
        exact IsIntegrallyClosed.of_equiv (show productChartSubalgebra C.1 a ≃+* productChartSubring C.1 a from
          { toFun := fun x => ⟨⟨x, mem_adjoinRange_of_mem_productChartSubalgebra C.1 _ x.2⟩, x.2⟩
            invFun := fun x => ⟨((x : adjoinRange K a) : Ω), x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_mul' := fun _ _ => rfl
            map_add' := fun _ _ => rfl })
      X_mem := fun C x hx => by
        obtain ⟨l, hl⟩ := (mem_boundaryParams_iff C.1 x).1 hx
        refine ⟨?_, fun h0 => C.1.monomialCoords_ne_zero l ?_⟩
        · change (x : Ω) ∈ productChartSubalgebra C.1 a
          rw [← hl]
          exact centerRing_le_productChartSubalgebra C.1 (C.1.x_mem l).1
        · rw [hl, h0]
          rfl
      le_R := fun C C' h f hf => productChartSubalgebra_mono h.centerRing_le hf
      le_X := fun C C' h x hx => by
        obtain ⟨l, hl⟩ := (mem_boundaryParams_iff C.1 x).1 hx
        obtain ⟨e, he, he1, m, hm⟩ := (C'.1.isMonomial_iff).1 (h.2 l)
        exact exists_unit_mul_prod_boundaryParams_zpow C'.1 x e (centerRing_le_productChartSubalgebra C'.1 he) he1 m (by rw [← hl, hm])
      den := fun C C' h f hf => by
        obtain ⟨b, hb, hfb, u, hu, hu1, m, hbm⟩ := exists_monomial_denominator_of_isDominatedBy (a := a) h _ hf
        obtain ⟨u', hu', hu'1, c, hc⟩ := exists_unit_mul_prod_boundaryParams_zpow C'.1 ⟨b, mem_adjoinRange_of_mem_productChartSubalgebra C.1 _ hb⟩ u hu hu1 m hbm
        exact ⟨⟨b, mem_adjoinRange_of_mem_productChartSubalgebra C.1 _ hb⟩, hb, hfb, u', hu', hu'1, c, hc⟩
      elu := fun C Ψ h0 => by
        obtain ⟨C', hG', hle, hC'⟩ := exists_isDominatedBy_isMonomial_productChartSubalgebra hw hG hE C.1 C.2 (Ψ.image Subtype.val) (by
          intro ψ hψ
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hψ
          refine ⟨y.2, fun h => h0 ?_⟩
          rwa [show y = 0 from Subtype.ext h] at hy)
        refine ⟨⟨C', hG'⟩, hle, fun ψ hψ => ?_⟩
        obtain ⟨h1, u, hu, hu1, m, hm⟩ := hC' _ (Finset.mem_image_of_mem _ hψ)
        exact ⟨h1, exists_unit_mul_prod_boundaryParams_zpow C' ψ u hu hu1 m hm⟩ }
  exact ⟨𝒜, Equiv.refl _, fun C f => Iff.rfl, fun C x => mem_boundaryParams_iff C.1 x, fun C C' => Iff.rfl,
    fun c => Iff.rfl⟩

end Desingularization.LogResolution.LocalUniformizationCharts

end AtlasOfCharts

namespace Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField
theorem existsAtlasOfCharts : PushedBall.ExistsAtlasOfCharts := exists_atlasOfCharts
end Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField
