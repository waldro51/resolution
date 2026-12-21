module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ImageCharts

@[expose] public section

section FullSupportNorm

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionNorms
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem toFun_zero (η : SeminormPoint k K) : η.v 0 = 0 := by
  have h := η.supp 0 (zero_mem _)
  exact h.2 (fun hu => hu.2.1 rfl)

theorem toFun_mul_of_support_eq_top (η : SeminormPoint k K) (hR : η.R = ⊤) (x y : K) : η.v (x * y) = η.v x * η.v y :=
  η.mul x (by simp [hR]) y (by simp [hR])

theorem toFun_prod_of_support_eq_top (η : SeminormPoint k K) (hR : η.R = ⊤) {ι : Type*} (t : Finset ι) (f : ι → K) :
    η.v (∏ x ∈ t, f x) = ∏ x ∈ t, η.v (f x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using η.one
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, toFun_mul_of_support_eq_top η hR, ih]

theorem toFun_pow_of_support_eq_top (η : SeminormPoint k K) (hR : η.R = ⊤) (x : K) (n : ℕ) : η.v (x ^ n) = η.v x ^ n := by
  induction n with
  | zero => simpa using η.one
  | succ n ih => rw [pow_succ, toFun_mul_of_support_eq_top η hR, ih, pow_succ]

theorem exists_toFun_sum_le_of_support_eq_top (η : SeminormPoint k K) (hR : η.R = ⊤) {ι : Type*} {t : Finset ι} (ht : t.Nonempty) (f : ι → K) :
    ∃ j ∈ t, η.v (∑ x ∈ t, f x) ≤ η.v (f j) := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp⟩
  | cons a t ha hs ih =>
    obtain ⟨j, hj, hle⟩ := ih
    rw [Finset.sum_cons]
    have hadd := η.add (f a) (by simp [hR]) (∑ x ∈ t, f x) (by simp [hR])
    rcases le_total (η.v (f a)) (η.v (∑ x ∈ t, f x)) with h | h
    · exact ⟨j, Finset.mem_cons.2 (Or.inr hj), hadd.trans (max_le (h.trans hle) hle)⟩
    · exact ⟨a, Finset.mem_cons_self a t, hadd.trans (max_le le_rfl h)⟩

end

theorem exists_ringHom_comp_eq_of_forall_eq_div {A F Ω : Type*} [CommRing A] [IsDomain A] [Field F] [Field Ω] (ψ : A →+* F) (φ : A →+* Ω)
    (hψ : Function.Injective ψ) (hφ : Function.Injective φ) (hs : ∀ z, ∃ p q, z = ψ p / ψ q) :
    ∃ G : F →+* Ω, ∀ p, G (ψ p) = φ p := by
  let _ : Algebra A F := ψ.toAlgebra
  have : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).2 hψ
  have : IsFractionRing A F := IsFractionRing.of_field A F hs
  exact ⟨IsFractionRing.lift hφ, fun p => IsFractionRing.lift_algebraMap hφ p⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionNorms

end FullSupportNorm

section PureTranscendentalEvaluation

open scoped BigOperators NNReal
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionNorms
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}

theorem radiusPow_eq_prod (c : Fin s → ℝ) (d : Fin s →₀ ℕ) : radiusPow c d = ∏ a, c a ^ d a := by
  unfold radiusPow
  exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

theorem eval₂Hom_injective_of_isPureTranscendentalBy {i : K →ₐ[k] K'} {v : Fin s → K'} (hV : IsPureTranscendentalBy i v) :
    Function.Injective (MvPolynomial.eval₂Hom (i : K →+* K') v) := by
  let iF : K →+* i.fieldRange := (i : K →+* K').codRestrict i.fieldRange (fun f => ⟨f, rfl⟩)
  have hcomp : (algebraMap i.fieldRange K').comp iF = (i : K →+* K') := RingHom.ext fun _ => rfl
  have hA : Function.Injective (MvPolynomial.aeval v : MvPolynomial (Fin s) i.fieldRange →ₐ[i.fieldRange] K') :=
    algebraicIndependent_iff_injective_aeval.1 hV.1
  have hM : Function.Injective (MvPolynomial.map iF : MvPolynomial (Fin s) K → _) :=
    MvPolynomial.map_injective _ iF.injective
  intro p q hpq
  apply hM
  apply hA
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hcomp]
  simpa using hpq

theorem eval₂_mem_adjoin {i : K →ₐ[k] K'} {v : Fin s → K'} {S : Set K'} (hi : ∀ f, i f ∈ S) (hv : ∀ a, v a ∈ S)
    (p : MvPolynomial (Fin s) K) : MvPolynomial.eval₂ (i : K →+* K') v p ∈ Algebra.adjoin k S := by
  induction p using MvPolynomial.induction_on with
  | C f => simpa using Algebra.subset_adjoin (hi f)
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p a hp => simpa using mul_mem hp (Algebra.subset_adjoin (hv a))

theorem exists_eq_eval₂_div_of_isPureTranscendentalBy {i : K →ₐ[k] K'} {v : Fin s → K'} (hV : IsPureTranscendentalBy i v) (z : K') :
    ∃ p q : MvPolynomial (Fin s) K, z = MvPolynomial.eval₂ (i : K →+* K') v p / MvPolynomial.eval₂ (i : K →+* K') v q := by
  have hz : z ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range v) := by rw [hV.2]; trivial
  obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  have key : ∀ x ∈ Algebra.adjoin k (Set.range i ∪ Set.range v), ∃ p : MvPolynomial (Fin s) K,
      MvPolynomial.eval₂ (i : K →+* K') v p = x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨f, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨MvPolynomial.C f, by simp⟩
      · exact ⟨MvPolynomial.X a, by simp⟩
    | algebraMap c => exact ⟨MvPolynomial.C (algebraMap k K c), by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      exact ⟨p + q, by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      exact ⟨p * q, by simp⟩
  obtain ⟨p, rfl⟩ := key r hr
  obtain ⟨q, rfl⟩ := key t ht
  exact ⟨p, q, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionNorms

end PureTranscendentalEvaluation

section GaussTuple

open scoped BigOperators NNReal
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionNorms
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}
  {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_eq_of_isGaussTuple {L : IntermediateField k Ω} {u : Fin s → Ω} {c : Fin s → ℝ} (hc : ∀ a, 0 < c a)
    (hG : IsGaussTuple (normValuation Ω) L.val u (fun a => (c a).toNNReal)) (a : Fin s) : ‖u a‖ = c a := by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) (hG.1 a)
  simpa [Real.coe_toNNReal _ (hc a).le] using h

theorem le_norm_eval₂_of_isGaussTuple {P : K →ₐ[k] Ω} {L : IntermediateField k Ω} {u : Fin s → Ω} {c : Fin s → ℝ} (hc : ∀ a, 0 < c a)
    (hL : IsImageField P L) (hG : IsGaussTuple (normValuation Ω) L.val u (fun a => (c a).toNNReal)) (p : MvPolynomial (Fin s) K)
    (d : Fin s →₀ ℕ) : ‖P (p.coeff d)‖ * ∏ a, c a ^ d a ≤ ‖MvPolynomial.eval₂ (P : K →+* Ω) u p‖ := by
  let PL : K →+* L := (P : K →+* Ω).codRestrict L (fun f => (hL _).2 ⟨f, rfl⟩)
  have h := hG.2 (MvPolynomial.map PL p) d
  rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at h
  have hcomp : ((L.val : L →ₐ[k] Ω) : L →+* Ω).comp PL = (P : K →+* Ω) := RingHom.ext fun _ => rfl
  rw [hcomp] at h
  have h2 := NNReal.coe_le_coe.2 h
  simpa [Real.coe_toNNReal _ (hc _).le, PL] using h2

theorem exists_norm_eval₂_le_of_isGaussTuple {P : K →ₐ[k] Ω} {L : IntermediateField k Ω} {u : Fin s → Ω} {c : Fin s → ℝ} (hc : ∀ a, 0 < c a)
    (hG : IsGaussTuple (normValuation Ω) L.val u (fun a => (c a).toNNReal)) {p : MvPolynomial (Fin s) K} (hp : p ≠ 0) :
    ∃ d ∈ p.support, ‖MvPolynomial.eval₂ (P : K →+* Ω) u p‖ ≤ ‖P (p.coeff d)‖ * ∏ a, c a ^ d a := by
  have hne : p.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
  rw [MvPolynomial.eval₂_eq']
  obtain ⟨d, hd, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
    (fun d => (P : K →+* Ω) (p.coeff d) * ∏ a, u a ^ d a)
  refine ⟨d, hd, hle.trans (le_of_eq ?_)⟩
  simp [norm_prod, norm_pow, norm_eq_of_isGaussTuple hc hG]

theorem le_toFun_eval₂_of_isGaussExtension {i : K →ₐ[k] K'} {v : Fin s → K'} {c : Fin s → ℝ} {η : SeminormPoint k K} {η' : SeminormPoint k K'}
    (hR : η.R = ⊤) (hE : IsGaussExtension i v c η η') (p : MvPolynomial (Fin s) K) (d : Fin s →₀ ℕ) :
    η.v (p.coeff d) * ∏ a, c a ^ d a ≤ η'.v (MvPolynomial.eval₂ (i : K →+* K') v p) := by
  have h := hE.2.2.2 p (fun d => by simp [hR]) d
  rwa [radiusPow_eq_prod] at h

theorem exists_toFun_eval₂_le_of_isGaussExtension {i : K →ₐ[k] K'} {v : Fin s → K'} {c : Fin s → ℝ} {η : SeminormPoint k K} {η' : SeminormPoint k K'}
    (hR' : η'.R = ⊤) (hE : IsGaussExtension i v c η η') {p : MvPolynomial (Fin s) K} (hp : p ≠ 0) :
    ∃ d ∈ p.support, η'.v (MvPolynomial.eval₂ (i : K →+* K') v p) ≤ η.v (p.coeff d) * ∏ a, c a ^ d a := by
  have hne : p.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
  rw [MvPolynomial.eval₂_eq']
  obtain ⟨d, hd, hle⟩ := exists_toFun_sum_le_of_support_eq_top η' hR' hne (fun d => (i : K →+* K') (p.coeff d) * ∏ a, v a ^ d a)
  refine ⟨d, hd, hle.trans (le_of_eq ?_)⟩
  rw [toFun_mul_of_support_eq_top η' hR', toFun_prod_of_support_eq_top η' hR']
  simp only [toFun_pow_of_support_eq_top η' hR', hE.2.2.1]
  rw [hE.1.2]
  rfl

theorem norm_eval₂_eq_toFun_eval₂ {i : K →ₐ[k] K'} {v : Fin s → K'} {c : Fin s → ℝ} {η : SeminormPoint k K} {η' : SeminormPoint k K'}
    {P : K →ₐ[k] Ω} {L : IntermediateField k Ω} {u : Fin s → Ω} (hc : ∀ a, 0 < c a)
    (hP : IsIsometricEmbedding η P) (hR' : η'.R = ⊤) (hL : IsImageField P L) (hE : IsGaussExtension i v c η η')
    (hG : IsGaussTuple (normValuation Ω) L.val u (fun a => (c a).toNNReal)) (p : MvPolynomial (Fin s) K) :
    ‖MvPolynomial.eval₂ (P : K →+* Ω) u p‖ = η'.v (MvPolynomial.eval₂ (i : K →+* K') v p) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [toFun_zero]
  apply le_antisymm
  · obtain ⟨d, -, h⟩ := exists_norm_eval₂_le_of_isGaussTuple (P := P) hc hG hp
    refine h.trans ?_
    rw [hP.2]
    exact le_toFun_eval₂_of_isGaussExtension hP.1 hE p d
  · obtain ⟨d, -, h⟩ := exists_toFun_eval₂_le_of_isGaussExtension hR' hE hp
    refine h.trans ?_
    rw [← hP.2]
    exact le_norm_eval₂_of_isGaussTuple hc hL hG p d

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionNorms

end GaussTuple

section IsometricGaussExtension

open scoped BigOperators NNReal
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionNorms
universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isometricEmbeddingExtendsToGauss : IsometricEmbeddingExtendsToGauss k := by
  intro K K' _ _ _ _ Ω _ _ _ _ s η η' i v c P L u hP hL hV hE hc hG
  have hφ : Function.Injective (MvPolynomial.eval₂Hom (P : K →+* Ω) u) := by
    rw [injective_iff_map_eq_zero]
    intro p hp0
    by_contra hp
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hp
    have h := le_norm_eval₂_of_isGaussTuple hc hL hG p d
    have hpos : 0 < ‖P (p.coeff d)‖ * ∏ a, c a ^ d a :=
      mul_pos (norm_pos_iff.2 ((map_ne_zero P).2 hd)) (Finset.prod_pos fun a _ => pow_pos (hc a) _)
    have h0 : MvPolynomial.eval₂ (P : K →+* Ω) u p = 0 := hp0
    rw [h0, norm_zero] at h
    linarith
  have hA : ∀ r : MvPolynomial (Fin s) K, MvPolynomial.eval₂ (i : K →+* K') v r ∈ η'.R := fun r =>
    hE.2.1.1 (eval₂_mem_adjoin (S := i '' (η.R : Set K) ∪ Set.range v)
      (fun f => Or.inl ⟨f, by simp [hP.1], rfl⟩) (fun a => Or.inr ⟨a, rfl⟩) r)
  have hR' : η'.R = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨p, q, rfl⟩ := exists_eq_eval₂_div_of_isPureTranscendentalBy hV z
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hq
    have hpos : 0 < η'.v (MvPolynomial.eval₂ (i : K →+* K') v q) := by
      refine lt_of_lt_of_le (mul_pos ?_ (Finset.prod_pos fun a _ => pow_pos (hc a) _)) (le_toFun_eval₂_of_isGaussExtension hP.1 hE q d)
      rw [← hP.2]
      exact norm_pos_iff.2 ((map_ne_zero P).2 hd)
    have hU : IsUnitIn η'.R (MvPolynomial.eval₂ (i : K →+* K') v q) := by
      by_contra h
      exact hpos.ne' ((η'.supp _ (hA q)).2 h)
    rw [div_eq_mul_inv]
    exact mul_mem (hA p) hU.2.2
  obtain ⟨G, hGψ⟩ := exists_ringHom_comp_eq_of_forall_eq_div (MvPolynomial.eval₂Hom (i : K →+* K') v)
    (MvPolynomial.eval₂Hom (P : K →+* Ω) u) (eval₂Hom_injective_of_isPureTranscendentalBy hV) hφ (exists_eq_eval₂_div_of_isPureTranscendentalBy hV)
  have hG' : ∀ p, G (MvPolynomial.eval₂ (i : K →+* K') v p) = MvPolynomial.eval₂ (P : K →+* Ω) u p := hGψ
  have hk : ∀ x : k, G (algebraMap k K' x) = algebraMap k Ω x := by
    intro x
    have h1 : algebraMap k K' x = MvPolynomial.eval₂ (i : K →+* K') v (MvPolynomial.C (algebraMap k K x)) := by
      simp
    rw [h1, hG']
    simp
  let P' : K' →ₐ[k] Ω := { G with commutes' := hk }
  have hPi : ∀ f, P' (i f) = P f := fun f => by
    have h1 : i f = MvPolynomial.eval₂ (i : K →+* K') v (MvPolynomial.C f) := by simp
    show G (i f) = P f
    rw [h1, hG']
    simp
  have hPv : ∀ a, P' (v a) = u a := fun a => by
    have h1 : v a = MvPolynomial.eval₂ (i : K →+* K') v (MvPolynomial.X a) := by simp
    show G (v a) = u a
    rw [h1, hG']
    simp
  refine ⟨P', ⟨hR', ?_⟩, ?_, hPi, hPv⟩
  · intro z
    obtain ⟨p, q, rfl⟩ := exists_eq_eval₂_div_of_isPureTranscendentalBy hV z
    show ‖G _‖ = _
    rw [map_div₀, hG', hG', norm_div]
    rcases eq_or_ne q 0 with rfl | hq
    · simp [toFun_zero]
    have hq' : MvPolynomial.eval₂ (i : K →+* K') v q ≠ 0 := by
      have := (map_ne_zero_iff _ (eval₂Hom_injective_of_isPureTranscendentalBy hV)).2 hq
      simpa using this
    have hφq : MvPolynomial.eval₂ (P : K →+* Ω) u q ≠ 0 := by
      have := (map_ne_zero_iff _ hφ).2 hq
      simpa using this
    have hmul : η'.v (MvPolynomial.eval₂ (i : K →+* K') v p / MvPolynomial.eval₂ (i : K →+* K') v q) *
        η'.v (MvPolynomial.eval₂ (i : K →+* K') v q) = η'.v (MvPolynomial.eval₂ (i : K →+* K') v p) := by
      rw [← toFun_mul_of_support_eq_top η' hR', div_mul_cancel₀ _ hq']
    have hqpos : 0 < η'.v (MvPolynomial.eval₂ (i : K →+* K') v q) := by
      rw [← norm_eval₂_eq_toFun_eval₂ hc hP hR' hL hE hG q]
      exact norm_pos_iff.2 hφq
    rw [norm_eval₂_eq_toFun_eval₂ hc hP hR' hL hE hG p, norm_eval₂_eq_toFun_eval₂ hc hP hR' hL hE hG q, eq_comm, eq_div_iff hqpos.ne']
    exact hmul
  · intro z
    constructor
    · intro hz
      have hle : adjoinTuple L u ≤ P'.fieldRange := by
        refine sup_le (fun x hx => ?_) (IntermediateField.adjoin_le_iff.2 ?_)
        · obtain ⟨f, rfl⟩ := (hL x).1 hx
          exact AlgHom.mem_fieldRange.2 ⟨i f, hPi f⟩
        · rintro _ ⟨a, rfl⟩
          exact AlgHom.mem_fieldRange.2 ⟨v a, hPv a⟩
      exact AlgHom.mem_fieldRange.1 (hle hz)
    · rintro ⟨f, rfl⟩
      have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ (adjoinTuple L u).comap P' := by
        refine IntermediateField.adjoin_le_iff.2 ?_
        rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
        · show P' (i f) ∈ adjoinTuple L u
          rw [hPi]
          exact (le_sup_left : L ≤ adjoinTuple L u) ((hL _).2 ⟨f, rfl⟩)
        · show P' (v a) ∈ adjoinTuple L u
          rw [hPv]
          exact (le_sup_right : IntermediateField.adjoin k (Set.range u) ≤ adjoinTuple L u)
            (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩)
      rw [hV.2] at hle
      exact hle IntermediateField.mem_top

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

end IsometricGaussExtension
