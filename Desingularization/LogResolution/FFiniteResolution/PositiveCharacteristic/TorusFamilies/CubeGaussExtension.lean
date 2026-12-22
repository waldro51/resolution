module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.IntegrallyClosedPolynomialAdjoin

@[expose] public section

section AdjoinAwayProd

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGaussExtensionExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def adjoinAwayProd (i : K →ₐ[k] L) (W : Subalgebra k K) {ι : Type} [Fintype ι] (v : ι → L) : Subalgebra k L :=
  localizationAway (W.map i ⊔ Algebra.adjoin k (Set.range v)) (∏ a, v a)

section
variable (i : K →ₐ[k] L) (W : Subalgebra k K) {ι : Type} [Fintype ι] (v : ι → L)

theorem map_sup_adjoin_le_adjoinAwayProd : W.map i ⊔ Algebra.adjoin k (Set.range v) ≤ adjoinAwayProd i W v :=
  fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem prod_inv_mem_adjoinAwayProd : (∏ a, v a)⁻¹ ∈ adjoinAwayProd i W v := Algebra.subset_adjoin (Or.inr rfl)

theorem var_mem_adjoinAwayProd (a : ι) : v a ∈ adjoinAwayProd i W v := map_sup_adjoin_le_adjoinAwayProd i W v (var_mem_sup_adjoin _ v a)

theorem apply_mem_adjoinAwayProd {f : K} (hf : f ∈ W) : i f ∈ adjoinAwayProd i W v :=
  map_sup_adjoin_le_adjoinAwayProd i W v ((le_sup_left : W.map i ≤ _) ((apply_mem_map_iff i W f).2 hf))

theorem var_inv_mem_adjoinAwayProd (hv0 : ∀ a, v a ≠ 0) (a : ι) : (v a)⁻¹ ∈ adjoinAwayProd i W v := by
  classical
  have hP0 : (∏ b ∈ Finset.univ.erase a, v b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => hv0 b
  have e : (v a)⁻¹ = (∏ a, v a)⁻¹ * ∏ b ∈ Finset.univ.erase a, v b := by
    rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ a), mul_inv, mul_assoc, inv_mul_cancel₀ hP0,
      mul_one]
  rw [e]
  exact mul_mem (prod_inv_mem_adjoinAwayProd i W v) (prod_mem fun b _ => var_mem_adjoinAwayProd i W v b)

theorem mem_adjoinAwayProd_of_isIntegral (hB : SubalgebraSpecProperties k) {W : Subalgebra k K} (hW : IsPoint W) (hv : AlgebraicIndependent i.fieldRange v)
    (htop : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) :
    ∀ x : L, IsIntegral (adjoinAwayProd i W v) x → x ∈ adjoinAwayProd i W v := by
  have hpt := hB.pt hW
  haveI : IsIntegrallyClosed W := hpt.2.2.2.2.2.1
  haveI : IsIntegrallyClosed (W.map i) :=
    IsIntegrallyClosed.of_equiv (Subalgebra.equivMapOfInjective W i i.toRingHom.injective).toRingEquiv
  haveI := isIntegrallyClosed_sup_adjoin_of_algebraicIndependent (W.map i) v (algebraicIndependent_of_le_fieldRange i _ (mem_fieldRange_of_mem_map i W) v hv)
  have hm : (∏ a, v a) ∈ W.map i ⊔ Algebra.adjoin k (Set.range v) := prod_mem fun a _ => var_mem_sup_adjoin _ v a
  have hm0 : (∏ a, v a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hv.ne_zero a
  haveI : IsIntegrallyClosed (adjoinAwayProd i W v) := isIntegrallyClosed_localizationAway hB (W.map i ⊔ Algebra.adjoin k (Set.range v)) hm hm0
  apply mem_of_isIntegral_of_isIntegrallyClosed (adjoinAwayProd i W v)
  intro z
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := exists_eq_div_of_adjoin_eq_top i W hpt.2.2.1 v htop z
  exact ⟨a, map_sup_adjoin_le_adjoinAwayProd i W v ha, b, map_sup_adjoin_le_adjoinAwayProd i W v hb, hb0, rfl⟩
end

theorem powIdeal_subset {π : IdealSheaf k K} {W : Subalgebra k K} (h : π W ⊆ W) (n : ℕ) : powIdeal π n W ⊆ W := by
  have h1 : Submodule.span W (π W) ≤ 1 :=
    Submodule.span_le.2 fun f hf => Submodule.mem_one.2 ⟨⟨f, h hf⟩, rfl⟩
  have h2 : ∀ n : ℕ, Submodule.span W (π W) ^ n ≤ 1 := by
    intro n
    induction n with
    | zero => rw [pow_zero]
    | succ n ih =>
      rw [pow_succ]
      refine Submodule.mul_le.2 fun a ha b hb => ?_
      obtain ⟨y, rfl⟩ := Submodule.mem_one.1 (ih ha)
      obtain ⟨z, rfl⟩ := Submodule.mem_one.1 (h1 hb)
      exact Submodule.mem_one.2 ⟨y * z, by rw [map_mul]⟩
  intro x hx
  obtain ⟨y, rfl⟩ := Submodule.mem_one.1 (h2 n hx)
  exact y.2

theorem one_mem_powIdeal {π : IdealSheaf k K} {W : Subalgebra k K} (h : (1 : K) ∈ π W) (n : ℕ) : (1 : K) ∈ powIdeal π n W := by
  have := Submodule.pow_mem_pow (Submodule.span W (π W)) (Submodule.subset_span h) n
  rw [one_pow] at this
  exact this

theorem cubeChart_eq_adjoinAwayProd (i : K →ₐ[k] L) {π : IdealSheaf k K} {W : Subalgebra k K} {ι : Type} [Fintype ι] (v : ι → L) (N : ι → ℕ)
    (hsub : π W ⊆ W) (h1 : (1 : K) ∈ π W) (hv0 : ∀ a, v a ≠ 0)
    (hnorm : ∀ x : L, IsIntegral (adjoinAwayProd i W v) x → x ∈ adjoinAwayProd i W v) : cubeChart i W π v N = adjoinAwayProd i W v := by
  unfold cubeChart
  have hin : Algebra.adjoin k ((W.map i : Set L) ∪ Set.range v ∪ ⋃ a, (fun f => i f / v a) '' powIdeal π (N a) W) =
      adjoinAwayProd i W v := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro x ((hx | ⟨a, rfl⟩) | hx)
      · exact map_sup_adjoin_le_adjoinAwayProd i W v ((le_sup_left : W.map i ≤ _) hx)
      · exact var_mem_adjoinAwayProd i W v a
      · obtain ⟨a, hx⟩ := Set.mem_iUnion.1 hx
        obtain ⟨f, hf, rfl⟩ := hx
        show i f / v a ∈ _
        rw [div_eq_mul_inv]
        exact mul_mem (apply_mem_adjoinAwayProd i W v (powIdeal_subset hsub _ hf)) (var_inv_mem_adjoinAwayProd i W v hv0 a)
    · apply Algebra.adjoin_le
      rintro x (hx | hx)
      · refine (sup_le (fun y hy => Algebra.subset_adjoin (Or.inl (Or.inl hy))) (Algebra.adjoin_le ?_) :
          W.map i ⊔ Algebra.adjoin k (Set.range v) ≤ _) hx
        rintro _ ⟨a, rfl⟩
        exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))
      · rw [Set.mem_singleton_iff] at hx
        rw [hx, ← Finset.prod_inv_distrib]
        refine prod_mem fun a _ => Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.2 ⟨a, 1, one_mem_powIdeal h1 _, ?_⟩))
        simp
  rw [hin]
  exact normalization_eq_of_forall_isIntegral _ hnorm

theorem adjoinAwayProd_le_laurentSubalgebra (i : K →ₐ[k] L) (w : SeminormPoint k K) {ι : Type} [Fintype ι] (v : ι → L) (hv0 : ∀ a, v a ≠ 0) :
    adjoinAwayProd i w.R v ≤ laurentSubalgebra (i := i) (w := w) (v := v) := by
  apply Algebra.adjoin_le
  rintro x (hx | hx)
  · refine (sup_le (fun y hy => ?_) (Algebra.adjoin_le ?_) :
      w.R.map i ⊔ Algebra.adjoin k (Set.range v) ≤ laurentSubalgebra (i := i) (w := w) (v := v)) hx
    · obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hy
      exact memLaurentRing_apply_of_mem_support hf
    · rintro _ ⟨a, rfl⟩
      exact memLaurentRing_var a
  · rw [Set.mem_singleton_iff] at hx
    rw [hx]
    have hm0 : (∏ a, v a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hv0 a
    exact ⟨1, 1, by rw [pow_one, inv_mul_cancel₀ hm0, map_one]⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGaussExtensionExists

end AdjoinAwayProd

section SpecMembership

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGaussExtensionExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem mem_of_apply_mem_of_mem_spec (hB : SubalgebraSpecProperties k) (i : K →ₐ[k] L) (W : Subalgebra k K) {ι : Type} [Fintype ι] (v : ι → L)
    (hv : AlgebraicIndependent i.fieldRange v) {R' : Subalgebra k L} (hR' : R' ∈ spec (adjoinAwayProd i W v))
    (hunit : ∀ f ∈ W, IsUnitIn R' (i f) → IsUnitIn W f) {x : K} (hx : i x ∈ R') : x ∈ W := by
  obtain ⟨D, hD⟩ : ∃ D, D = W.map i ⊔ Algebra.adjoin k (Set.range v) := ⟨_, rfl⟩
  obtain ⟨m, hmd⟩ : ∃ m, m = ∏ a, v a := ⟨_, rfl⟩
  have hR'' : R' ∈ spec (localizationAway D m) := by rw [hD, hmd]; exact hR'
  have hm : m ∈ D := by
    rw [hmd, hD]; exact prod_mem fun a _ => var_mem_sup_adjoin (W.map i) v a
  have hm0 : m ≠ 0 := by rw [hmd]; exact Finset.prod_ne_zero_iff.2 fun a _ => hv.ne_zero a
  obtain ⟨hl', hle, hdiv⟩ := (hB.spec_iff).1 hR''
  have hDa : D ≤ localizationAway D m := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hinv : m⁻¹ ∈ R' := hle (Algebra.subset_adjoin (Or.inr rfl))
  have hS : ∀ x ∈ W.map i, x ∈ i.fieldRange := mem_fieldRange_of_mem_map i W
  have hSD : ∀ y ∈ W.map i, y ∈ D := fun y hy => by rw [hD]; exact (le_sup_left : W.map i ≤ _) hy
  have hSR : ∀ y ∈ W.map i, y ∈ R' := fun y hy => hle (hDa (hSD y hy))
  have hvR : ∀ a, v a ∈ R' := fun a => hle (hDa (by rw [hD]; exact var_mem_sup_adjoin (W.map i) v a))
  obtain ⟨c, hc, s, hs, hsu, hxe⟩ := hdiv (i x) hx
  obtain ⟨n1, hn1⟩ := (hB.mem_away hm hm0).1 hc
  obtain ⟨n2, hn2⟩ := (hB.mem_away hm hm0).1 hs
  have hcD : m ^ (n1 + n2) * c ∈ D := by
    rw [pow_add, mul_comm (m ^ n1), mul_assoc]; exact mul_mem (pow_mem hm _) hn1
  have hsD : m ^ (n1 + n2) * s ∈ D := by
    rw [pow_add, mul_assoc]; exact mul_mem (pow_mem hm _) hn2
  rw [hD, ← mem_adjoin_iff_mem_sup, Algebra.adjoin_range_eq_range_aeval] at hcD hsD
  obtain ⟨Q, hQ⟩ := (AlgHom.mem_range _).1 hcD
  obtain ⟨P, hP⟩ := (AlgHom.mem_range _).1 hsD
  have hs0 : s ≠ 0 := hsu.2.1
  have key : i x * MvPolynomial.aeval v P = MvPolynomial.aeval v Q := by
    rw [hP, hQ, hxe]; field_simp
  have hU : IsUnitIn R' (m ^ (n1 + n2) * s) := by
    refine ⟨mul_mem (pow_mem (hle (hDa hm)) _) hsu.1, mul_ne_zero (pow_ne_zero _ hm0) hs0, ?_⟩
    rw [mul_inv, ← inv_pow]; exact mul_mem (pow_mem hinv _) hsu.2.2
  obtain ⟨d, hd⟩ : ∃ d, IsUnitIn R' ((AddMonoidAlgebra.coeff P d : W.map i) : L) := by
    by_contra hall
    push Not at hall
    have := aeval_mem_nonUnitsIn hB hl' (W.map i) v hvR P fun d => ⟨hSR _ (AddMonoidAlgebra.coeff P d).2, hall d⟩
    rw [hP] at this
    exact this.2 hU
  have hce := mul_coeff_eq_of_mul_aeval_eq i (W.map i) hS v hv (i x) ⟨x, rfl⟩ P Q key d
  obtain ⟨b, hb, hbe⟩ := Subalgebra.mem_map.1 (AddMonoidAlgebra.coeff P d).2
  obtain ⟨a, ha, hae⟩ := Subalgebra.mem_map.1 (AddMonoidAlgebra.coeff Q d).2
  rw [← hbe, ← hae, ← map_mul] at hce
  rw [← hbe] at hd
  have hxb : x * b = a := i.toRingHom.injective hce
  have hbu : IsUnitIn W b := hunit b hb hd
  have e : x = a * b⁻¹ := by rw [← hxb, mul_assoc, mul_inv_cancel₀ hbu.2.1, mul_one]
  rw [e]
  exact mul_mem ha hbu.2.2

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGaussExtensionExists

end SpecMembership

section LeOneSubalgebra

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGaussExtensionExists
universe u

namespace CubeGaussExtensionExists
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem isIntegral_of_le {D E : Subalgebra k L} (h : D ≤ E) {x : L} (hx : IsIntegral D x) : IsIntegral E x := by
  obtain ⟨p, hm, hp⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hp

def leOneSubalgebra (η : SeminormPoint k L) : Subalgebra k L where
  carrier := {x | x ∈ η.R ∧ η.v x ≤ 1}
  mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
    rw [η.mul x hx.1 y hy.1]; exact mul_le_one₀ hx.2 (η.nonneg y) hy.2⟩
  add_mem' := fun {x y} hx hy => ⟨AddMemClass.add_mem hx.1 hy.1, (η.add x hx.1 y hy.1).trans (max_le hx.2 hy.2)⟩
  algebraMap_mem' c := ⟨Subalgebra.algebraMap_mem _ c, η.triv c⟩
end CubeGaussExtensionExists

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end LeOneSubalgebra

section CubeGaussExtension

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGaussExtensionExists
universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubeGaussExtensionExists_of_gaussNormProperties (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hP : ValuativePointProperties k) (hM : ModelProperties k) (hG : GaussNormProperties k) :
    CubeGaussExtensionExists k := by
  intro A B i ι _ v N hC w hw r hrq
  have hX : IsNormalSeparatedVariety A.F.X := A.F.var
  obtain ⟨hwX, hw1, R, hRX, hcen⟩ := hw
  have hv := hC.indep
  have hv0 : ∀ a, v a ≠ 0 := fun a => hv.ne_zero a
  have hopen : IsOpenIn A.F.X A.F.X := ⟨subset_rfl, fun R hR => hV.pt hX hR⟩
  have hnm : 0 < A.idealNorm A.F.π w :=
    hM.pos (hM.self A.F).1 hopen A.F.idl (hM.self A.F).2.2.2 ⟨hwX, hw1, R, hRX, hcen⟩
  have hrpos : ∀ a, 0 < r a := fun a => lt_of_lt_of_le (pow_pos hnm _) (hrq a).1
  have hpow : ∀ n, ∀ f ∈ powIdeal A.F.π n R, w.v f ≤ A.idealNorm A.F.π w ^ n := by
    intro n f hf
    have hJ : IsCoherentIdeal A.F.X (powIdeal A.F.π n) := (hI.ops A.F.idl A.F.idl).2.2.1 n
    obtain ⟨-, -, T, hTf, ⟨t, htT, -⟩, hJT⟩ := hI.at_pt hopen hJ hRX
    have hTR : T ⊆ R := fun t ht => (hI.at_pt hopen hJ hRX).1 (by rw [hJT]; exact Submodule.subset_span ht)
    have h1 := (hP.norm hX hRX hcen hTf ⟨t, htT⟩ hTR hJT).2 f hf
    have h2 := (hP.norm_ops hX A.F.idl A.F.idl ⟨R, hRX, hcen⟩).2.2.1 n
    exact h1.trans (le_of_eq h2)
  have hRw : R ≤ w.R := hcen.1
  have hsubR : A.F.π R ⊆ R := idealSheaf_apply_subset hB hV hX A.F.idl hRX
  have hsubW : A.F.π w.R ⊆ w.R := idealSheaf_apply_subset hB hV hX A.F.idl hwX
  set D : Subalgebra k B.K := Algebra.adjoin k ((R.map i : Set B.K) ∪ Set.range v ∪
    ⋃ a, (fun f => i f / v a) '' powIdeal A.F.π (N a) R) with hDdef
  have hgen3 : ∀ a, ∀ f ∈ powIdeal A.F.π (N a) R, i f / v a ∈ D := fun a f hf =>
    Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.2 ⟨a, f, hf, rfl⟩))
  have hgen1 : ∀ f ∈ R, i f ∈ D := fun f hf => Algebra.subset_adjoin (Or.inl (Or.inl ((apply_mem_map_iff i R f).2 hf)))
  have hgen2 : ∀ a, v a ∈ D := fun a => Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))
  have hDE : D ≤ adjoinAwayProd i w.R v := by
    apply Algebra.adjoin_le
    rintro x ((hx | ⟨a, rfl⟩) | hx)
    · obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hx
      exact apply_mem_adjoinAwayProd i w.R v (hRw hf)
    · exact var_mem_adjoinAwayProd i w.R v a
    · obtain ⟨a, f, hf, rfl⟩ := Set.mem_iUnion.1 hx
      show i f / v a ∈ _
      rw [div_eq_mul_inv]
      exact mul_mem (apply_mem_adjoinAwayProd i w.R v (hRw (powIdeal_subset hsubR _ hf))) (var_inv_mem_adjoinAwayProd i w.R v hv0 a)
  have hDL : ∀ x ∈ D, MemLaurentRing i w v x := fun x hx => adjoinAwayProd_le_laurentSubalgebra i w v hv0 (hDE hx)
  have hvinv : ∀ a, gaussSeminorm i w v r (v a)⁻¹ = (r a)⁻¹ := by
    intro a
    have e := gaussSeminorm_mul hv hrpos (memLaurentRing_var (i := i) (w := w) a) (memLaurentRing_var_inv hv0 a)
    rw [mul_inv_cancel₀ (hv0 a), gaussSeminorm_one hv hrpos, gaussSeminorm_var hv hrpos] at e
    exact eq_inv_of_mul_eq_one_right e.symm
  have hle1 : ∀ x ∈ D, gaussSeminorm i w v r x ≤ 1 := by
    let T1 : Subalgebra k B.K :=
      { carrier := {x | MemLaurentRing i w v x ∧ gaussSeminorm i w v r x ≤ 1}
        mul_mem' := fun {x y} hx hy => ⟨memLaurentRing_mul hx.1 hy.1, by
          rw [gaussSeminorm_mul hv hrpos hx.1 hy.1]; exact mul_le_one₀ hx.2 (gaussSeminorm_nonneg hv hrpos y) hy.2⟩
        add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, (gaussSeminorm_add_le_max hv hrpos hx.1 hy.1).trans (max_le hx.2 hy.2)⟩
        algebraMap_mem' := fun c => by
          show MemLaurentRing i w v (algebraMap k B.K c) ∧ gaussSeminorm i w v r (algebraMap k B.K c) ≤ 1
          rw [← i.commutes c]
          exact ⟨memLaurentRing_apply_of_mem_support (Subalgebra.algebraMap_mem _ c),
            by rw [gaussSeminorm_apply_of_mem_support hv hrpos (Subalgebra.algebraMap_mem _ c)]; exact w.triv c⟩ }
    have hDT : D ≤ T1 := by
      apply Algebra.adjoin_le
      rintro x ((hx | ⟨a, rfl⟩) | hx)
      · obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hx
        exact ⟨memLaurentRing_apply_of_mem_support (hRw hf), by rw [gaussSeminorm_apply_of_mem_support hv hrpos (hRw hf)]; exact (hcen.2 f hf).1⟩
      · exact ⟨memLaurentRing_var a, by rw [gaussSeminorm_var hv hrpos]; exact (hrq a).2⟩
      · obtain ⟨a, f, hf, rfl⟩ := Set.mem_iUnion.1 hx
        have hfw : f ∈ w.R := hRw (powIdeal_subset hsubR _ hf)
        show MemLaurentRing i w v (i f / v a) ∧ gaussSeminorm i w v r (i f / v a) ≤ 1
        rw [div_eq_mul_inv]
        refine ⟨memLaurentRing_mul (memLaurentRing_apply_of_mem_support hfw) (memLaurentRing_var_inv hv0 a), ?_⟩
        rw [gaussSeminorm_mul hv hrpos (memLaurentRing_apply_of_mem_support hfw) (memLaurentRing_var_inv hv0 a), gaussSeminorm_apply_of_mem_support hv hrpos hfw, hvinv, ← div_eq_mul_inv]
        exact (div_le_one (hrpos a)).2 ((hpow _ f hf).trans (hrq a).1)
    exact fun x hx => (hDT hx).2
  have hSN : IsNonarchimedeanMulSeminorm D (gaussSeminorm i w v r) :=
    ⟨gaussSeminorm_nonneg hv hrpos, gaussSeminorm_zero hv hrpos, gaussSeminorm_one hv hrpos,
      fun x hx y hy => gaussSeminorm_mul hv hrpos (hDL x hx) (hDL y hy),
      fun x hx y hy => gaussSeminorm_add_le_max hv hrpos (hDL x hx) (hDL y hy), hle1⟩
  obtain ⟨η, hηD, hην, -, -, -, -⟩ := hG.exists_pt hSN
  have hlocη := ((hB.spec_iff).1 hηD).2
  have hDη : D ≤ η.R := hlocη.1
  have hunitD : ∀ z ∈ D, gaussSeminorm i w v r z ≠ 0 → IsUnitIn η.R z := by
    intro z hz h0
    by_contra hn
    exact h0 (by rw [← hην z hz]; exact (η.supp z (hDη hz)).2 hn)
  have hWR : w.R ∈ spec R := (hV.gen hX hRX).2 ⟨hwX, hRw⟩
  have hlocW := ((hB.spec_iff).1 hWR).2
  have hνpos : ∀ f ∈ w.R, IsUnitIn w.R f → gaussSeminorm i w v r (i f) ≠ 0 := by
    intro f hf hu h0
    rw [gaussSeminorm_apply_of_mem_support hv hrpos hf] at h0
    exact ((w.supp f hf).1 h0) hu
  have hEη : adjoinAwayProd i w.R v ≤ η.R := by
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · refine (sup_le (fun y hy => ?_) (Algebra.adjoin_le ?_) :
        w.R.map i ⊔ Algebra.adjoin k (Set.range v) ≤ η.R) hx
      · obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hy
        obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hlocW.2 f hf
        have hu := hunitD (i b) (hgen1 b hb) (hνpos b (hRw hb) hbu)
        show i (a / b) ∈ η.R
        rw [map_div₀, div_eq_mul_inv]
        exact mul_mem (hDη (hgen1 a ha)) hu.2.2
      · rintro _ ⟨a, rfl⟩
        exact hDη (hgen2 a)
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      have hm : (∏ a, v a) ∈ D := prod_mem fun a _ => hgen2 a
      have hmν : gaussSeminorm i w v r (∏ a, v a) ≠ 0 := by
        have e := gaussSeminorm_aeval hv hrpos (i := i) (w := w) (∏ a, MvPolynomial.X a)
        rw [aeval_prod_X, weightedGaussNorm_prod_X hrpos] at e
        rw [e]; exact (Finset.prod_pos fun a _ => hrpos a).ne'
      exact (hunitD _ hm hmν).2.2
  have hηE : η.R ∈ spec (adjoinAwayProd i w.R v) := hB.mid hηD hDE hEη
  have hηνE : ∀ x ∈ adjoinAwayProd i w.R v, η.v x = gaussSeminorm i w v r x := by
    intro x hx
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hlocη.2 x (hEη hx)
    have hb0 : η.v b ≠ 0 := fun h0 => hbu.2.1 (by
      by_contra hb0'; exact ((η.supp b hbu.1).1 h0) hbu)
    have e1 : η.v (a / b) * η.v b = η.v a := by
      rw [← η.mul _ (hEη hx) _ hbu.1, div_mul_cancel₀ _ hbu.2.1]
    have e2 : gaussSeminorm i w v r (a / b) * gaussSeminorm i w v r b = gaussSeminorm i w v r a := by
      rw [← gaussSeminorm_mul hv hrpos (adjoinAwayProd_le_laurentSubalgebra i w v hv0 hx) (hDL b hb), div_mul_cancel₀ _ hbu.2.1]
    rw [hην a ha] at e1
    rw [hην b hb] at e1 hb0
    exact mul_right_cancel₀ hb0 (e1.trans e2.symm)
  have hvi : ∀ f ∈ w.R, η.v (i f) = w.v f := fun f hf =>
    (hηνE _ (apply_mem_adjoinAwayProd i w.R v hf)).trans (gaussSeminorm_apply_of_mem_support hv hrpos hf)
  have hunitW : ∀ f ∈ w.R, IsUnitIn η.R (i f) → IsUnitIn w.R f := by
    intro f hf hu
    by_contra hn
    have h0 := (w.supp f hf).2 hn
    rw [← hvi f hf] at h0
    exact ((η.supp _ hu.1).1 h0) hu
  have hcomap : ∀ f, i f ∈ η.R ↔ f ∈ w.R := fun f =>
    ⟨fun h => mem_of_apply_mem_of_mem_spec hB i w.R v hv hηE hunitW h, fun h => hEη (apply_mem_adjoinAwayProd i w.R v h)⟩
  have hres : ∀ f, w.v f = η.v (i f) := by
    intro f
    by_cases hf : f ∈ w.R
    · exact (hvi f hf).symm
    · rw [w.junk f hf, η.junk (i f) (fun h => hf ((hcomap f).1 h))]
  have hdom : Dominates η.R (w.R.map i) := by
    refine ⟨fun y hy => hEη (map_sup_adjoin_le_adjoinAwayProd i w.R v ((le_sup_left : w.R.map i ≤ _) hy)), fun y hy => ?_⟩
    obtain ⟨hy1, hy2⟩ := hy
    obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hy1
    have hnu : ¬ IsUnitIn w.R f := fun hu => hy2 ((isUnitIn_map_iff i w.R f).2 hu)
    have h0 : η.v (i f) = 0 := by rw [hvi f hf]; exact (w.supp f hf).2 hnu
    exact ⟨hEη (apply_mem_adjoinAwayProd i w.R v hf), (η.supp _ (hEη (apply_mem_adjoinAwayProd i w.R v hf))).1 h0⟩
  have hWpt : IsPoint w.R := by
    obtain ⟨A₀, hA₀, hWA, -⟩ := hV.pt hX hwX
    exact ⟨A₀, hA₀, hWA⟩
  have hnorm := mem_adjoinAwayProd_of_isIntegral i v hB hWpt hv hC.gen
  have hηB : η.R ∈ B.F.X := by
    rw [hC.X_eq]
    refine ⟨w.R, hwX, hdom, ?_⟩
    show η.R ∈ spec (cubeChart i w.R A.F.π v N)
    rw [cubeChart_eq_adjoinAwayProd i v N hsubW hw1 hv0 hnorm]
    exact hηE
  have hπη : (1 : B.K) ∈ B.F.π η.R := by
    rw [hC.π_eq _ hηB]
    exact Submodule.subset_span ⟨w.R, hwX, hdom, 1, hw1, (map_one i).symm⟩
  have hQE : cubeChart i R A.F.π v N ≤ adjoinAwayProd i w.R v :=
    Algebra.adjoin_le fun x hx => hnorm x (isIntegral_of_le hDE hx)
  have hQη : cubeChart i R A.F.π v N ≤ η.R := hQE.trans hEη
  have hQ1 : ∀ x ∈ cubeChart i R A.F.π v N, η.v x ≤ 1 := by
    have hle : cubeChart i R A.F.π v N ≤ leOneSubalgebra η := by
      apply Algebra.adjoin_le
      intro x hx
      have hxη : x ∈ η.R := hQη (Algebra.subset_adjoin hx)
      exact ⟨hxη, toFun_le_one_of_isIntegral η hDη (fun y hy => by rw [hην y hy]; exact hle1 y hy) hxη hx⟩
    exact fun x hx => (hle hx).2
  obtain ⟨R', hR'Q, hcR'⟩ := hP.cen_ex hQη hQ1
  have hQR' : cubeChart i R A.F.π v N ≤ R' := ((hB.spec_iff).1 hR'Q).2.1
  have hR'B : R' ∈ B.F.X := by
    rw [hC.X_eq]
    refine ⟨R, hRX, ⟨fun y hy => hQR' (le_normalization _ (Algebra.subset_adjoin (Or.inl (Or.inl hy)))),
      fun y hy => ?_⟩, hR'Q⟩
    obtain ⟨hy1, hy2⟩ := hy
    obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hy1
    have hnu : ¬ IsUnitIn R f := fun hu => hy2 ((isUnitIn_map_iff i R f).2 hu)
    have hlt : w.v f < 1 := (hcen.2 f hf).2.2 hnu
    have hmem : i f ∈ R' := hQR' (le_normalization _ (hgen1 f hf))
    rw [hres f] at hlt
    exact ⟨hmem, (hcR'.2 (i f) hmem).2.1 hlt⟩
  refine ⟨η, ⟨hηB, hπη, R', hR'B, hcR'⟩, ⟨?_, hres⟩, fun a => ?_⟩
  · ext f
    exact (hcomap f).symm
  · rw [hην (v a) (hgen2 a), gaussSeminorm_var hv hrpos]
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end CubeGaussExtension
