module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TranscendenceDegreeAlgebraicIndependent
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.EssentiallyFiniteTypePoints

@[expose] public section

section WordExpansionMap

section TorusPresentationLinearCoeff

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeLogSubmersiveOfLogSubmersive
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {L : Type u} [CommRing L] {σ : Type} [DecidableEq σ]

theorem coeff_single_one_mul (P Q : MvPowerSeries σ L) (t : σ) :
    coeff (Finsupp.single t 1) (P * Q) =
      constantCoeff P * coeff (Finsupp.single t 1) Q + coeff (Finsupp.single t 1) P * constantCoeff Q := by
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  rw [show (1 : ℕ) = 0 + 1 from rfl, Finset.Nat.antidiagonal_succ]
  simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem constantCoeff_and_coeff_single_one_add_X_pow (s t : σ) (n : ℕ) :
    constantCoeff ((1 + X s : MvPowerSeries σ L) ^ n) = 1 ∧
    coeff (Finsupp.single t 1) ((1 + X s : MvPowerSeries σ L) ^ n) = if s = t then (n : L) else 0 := by
  induction n with
  | zero => simp [MvPowerSeries.coeff_one]
  | succ n ih =>
    refine ⟨by simp [pow_succ], ?_⟩
    rw [pow_succ, coeff_single_one_mul, ih.1, ih.2]
    have hc : constantCoeff (1 + X s : MvPowerSeries σ L) = 1 := by simp
    have hl : coeff (Finsupp.single t 1) (1 + X s : MvPowerSeries σ L) = if s = t then 1 else 0 := by
      rw [map_add, MvPowerSeries.coeff_X, MvPowerSeries.coeff_one]
      by_cases h : s = t
      · subst h; simp
      · have h1 : Finsupp.single t 1 ≠ Finsupp.single s 1 := by
          intro e; exact h (Finsupp.single_left_injective one_ne_zero e).symm
        simp [h, h1]
    rw [hc, hl]
    split_ifs <;> push_cast <;> ring

theorem constantCoeff_and_coeff_single_prod_one_add_X_pow (s : Finset σ) (m : σ → ℕ) (t : σ) :
    constantCoeff (∏ i ∈ s, (1 + X i : MvPowerSeries σ L) ^ m i) = 1 ∧
    coeff (Finsupp.single t 1) (∏ i ∈ s, (1 + X i : MvPowerSeries σ L) ^ m i) =
      if t ∈ s then (m t : L) else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [MvPowerSeries.coeff_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine ⟨by rw [map_mul, ih.1, (constantCoeff_and_coeff_single_one_add_X_pow a a (m a)).1, one_mul], ?_⟩
    rw [coeff_single_one_mul, ih.1, ih.2, (constantCoeff_and_coeff_single_one_add_X_pow a t (m a)).1, (constantCoeff_and_coeff_single_one_add_X_pow a t (m a)).2]
    by_cases h : a = t
    · subst h; simp [ha]
    · have : (t ∈ insert a s) ↔ t ∈ s := by simp [Ne.symm h]
      simp [h, this]

end

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem coeff_single_expansion_of_isTorusPresentation {j : ℕ} {G : TorusGrading k K j} {p : LocalPresentation k K} (hp : IsTorusPresentation G p) (h : p.N = j)
    (l : Fin j → ℤ) (f : K) (hf : f ∈ G.pc l) (t : Fin p.N) :
    coeff (Finsupp.single t 1) (p.τ f) = f * (l (Fin.cast h t) : K) := by
  obtain ⟨-, -, h', hτ⟩ := hp
  have e := congrArg (coeff (Finsupp.single t 1)) (hτ l f hf)
  rw [coeff_single_one_mul, coeff_single_one_mul, (constantCoeff_and_coeff_single_prod_one_add_X_pow Finset.univ _ t).1, (constantCoeff_and_coeff_single_prod_one_add_X_pow Finset.univ _ t).1,
    (constantCoeff_and_coeff_single_prod_one_add_X_pow Finset.univ _ t).2, (constantCoeff_and_coeff_single_prod_one_add_X_pow Finset.univ _ t).2, p.id0] at e
  simp only [Finset.mem_univ, if_true, MvPowerSeries.constantCoeff_C, MvPowerSeries.coeff_C] at e
  have e2 : (((l (Fin.cast h' t)).toNat : ℕ) : K) - (((-l (Fin.cast h' t)).toNat : ℕ) : K) =
      (l (Fin.cast h' t) : K) := by
    have h0 := Int.toNat_sub_toNat_neg (l (Fin.cast h' t))
    have h1 : ((((l (Fin.cast h' t)).toNat : ℤ) - ((-l (Fin.cast h' t)).toNat : ℤ) : ℤ) : K) =
        (l (Fin.cast h' t) : K) := by rw [h0]
    push_cast at h1; exact h1
  have hs : Finsupp.single t 1 ≠ 0 := by simp
  simp only [hs, if_false, add_zero, mul_one] at e
  have hc : Fin.cast h t = Fin.cast h' t := rfl
  rw [hc, ← e2]
  linear_combination e

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeLogSubmersiveOfLogSubmersive

end TorusPresentationLinearCoeff

section DerivationCoeff

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeLogSubmersiveOfLogSubmersive
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem eq_of_isDerivation_of_eq_on_component {j : ℕ} (G : TorusGrading k K j) (i : K →ₐ[k] K') (D₁ D₂ : K → K')
    (h1a : ∀ x y, D₁ (x + y) = D₁ x + D₁ y) (h2a : ∀ x y, D₂ (x + y) = D₂ x + D₂ y)
    (h1m : ∀ x y, D₁ (x * y) = i x * D₁ y + D₁ x * i y) (h2m : ∀ x y, D₂ (x * y) = i x * D₂ y + D₂ x * i y)
    (hG : ∀ l, ∀ f ∈ G.pc l, D₁ f = D₂ f) : ∀ f, D₁ f = D₂ f := by
  have hsup : ∀ x ∈ ⨆ l, G.pc l, D₁ x = D₂ x := by
    intro x hx
    refine Submodule.iSup_induction (fun l => G.pc l) (motive := fun x => D₁ x = D₂ x) hx
      (fun l x hx => hG l x hx) ?_ (fun x y hx hy => by rw [h1a, h2a, hx, hy])
    have e1 := h1a 0 0
    have e2 := h2a 0 0
    simp only [add_zero] at e1 e2
    have z1 : D₁ 0 = 0 := by linear_combination -e1
    have z2 : D₂ 0 = 0 := by linear_combination -e2
    rw [z1, z2]
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
  have hib : i b ≠ 0 := fun h => hb0 ((map_eq_zero_iff i i.toRingHom.injective).mp h)
  have hab : a = a / b * b := by field_simp
  have e1 := h1m (a / b) b
  have e2 := h2m (a / b) b
  rw [← hab] at e1 e2
  have key : D₁ (a / b) * i b = D₂ (a / b) * i b := by
    linear_combination e2 - e1 + (1 : K') * (hsup a ha) - i (a / b) * (hsup b hb)
  exact mul_right_cancel₀ hib key

theorem coeff_single_isDerivation_of_constantCoeff_eq {σ : Type} [DecidableEq σ] (i : K →ₐ[k] K') (φ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K')
    (hφ : ∀ f, constantCoeff (φ f) = i f) (t : σ) :
    (∀ x y, coeff (Finsupp.single t 1) (φ (x + y)) =
      coeff (Finsupp.single t 1) (φ x) + coeff (Finsupp.single t 1) (φ y)) ∧
    (∀ x y, coeff (Finsupp.single t 1) (φ (x * y)) =
      i x * coeff (Finsupp.single t 1) (φ y) + coeff (Finsupp.single t 1) (φ x) * i y) := by
  refine ⟨fun x y => by rw [map_add, map_add], fun x y => ?_⟩
  rw [map_mul, coeff_single_one_mul, hφ, hφ]

theorem map_coeff_single_isDerivation_of_constantCoeff_eq_self {σ : Type} [DecidableEq σ] (i : K →ₐ[k] K') (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)
    (hτ : ∀ f, constantCoeff (τ f) = f) (t : σ) :
    (∀ x y, i (coeff (Finsupp.single t 1) (τ (x + y))) =
      i (coeff (Finsupp.single t 1) (τ x)) + i (coeff (Finsupp.single t 1) (τ y))) ∧
    (∀ x y, i (coeff (Finsupp.single t 1) (τ (x * y))) =
      i x * i (coeff (Finsupp.single t 1) (τ y)) + i (coeff (Finsupp.single t 1) (τ x)) * i y) := by
  refine ⟨fun x y => by rw [map_add, map_add, map_add], fun x y => ?_⟩
  rw [map_mul, coeff_single_one_mul, hτ, hτ, map_add, map_mul, map_mul]

section
variable {L : Type u} [Field L] [Algebra k L]

theorem coeff_compExpansion {σ₁ σ₂ : Type} (τ₁ : L → MvPowerSeries σ₁ L) (τ₂ : L → MvPowerSeries σ₂ L) (f : L)
    (d : σ₁ ⊕ σ₂ →₀ ℕ) : coeff d (compExpansion τ₁ τ₂ f) =
      coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ f))) :=
  rfl

theorem sumFinsuppEquivProdFinsupp_single_inl {α β : Type} (a : α) (n : ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inl a : α ⊕ β) n) = (Finsupp.single a n, 0) := by
  classical
  ext y
  · rw [Finsupp.fst_sumFinsuppEquivProdFinsupp]; simp only [Finsupp.single_apply, Sum.inl.injEq]
  · rw [Finsupp.snd_sumFinsuppEquivProdFinsupp]; simp

theorem sumFinsuppEquivProdFinsupp_single_inr {α β : Type} (a : β) (n : ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inr a : α ⊕ β) n) = (0, Finsupp.single a n) := by
  classical
  ext y
  · rw [Finsupp.fst_sumFinsuppEquivProdFinsupp]; simp
  · rw [Finsupp.snd_sumFinsuppEquivProdFinsupp]; simp only [Finsupp.single_apply, Sum.inr.injEq]

theorem sumFinsuppEquivProdFinsupp_zero {α β : Type} :
    Finsupp.sumFinsuppEquivProdFinsupp (0 : α ⊕ β →₀ ℕ) = (0, 0) := by
  ext y <;> simp

theorem constantCoeff_wordExpansion_singleton (q : LocalPresentation k L) (x : L) : constantCoeff ((wordExpansion [q]).τ x) = x := by
  show constantCoeff (compExpansion q.τ (fun f => (C f : MvPowerSeries Empty L)) x) = x
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_compExpansion, sumFinsuppEquivProdFinsupp_zero]
  simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_C, q.id0]

theorem coeff_single_inl_wordExpansion_pair (p q : LocalPresentation k L) (t : Fin p.N) (x : L) :
    coeff (Finsupp.single (Sum.inl t : Fin p.N ⊕ (wordExpansion [q]).σ) 1) ((wordExpansion [p, q]).τ x) =
      coeff (Finsupp.single t 1) (p.τ x) := by
  show coeff _ (compExpansion p.τ (wordExpansion [q]).τ x) = _
  rw [coeff_compExpansion, sumFinsuppEquivProdFinsupp_single_inl, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_wordExpansion_singleton]

theorem coeff_single_inr_wordExpansion_pair (p q : LocalPresentation k L) (t : Fin q.N) (x : L) :
    coeff (Finsupp.single (Sum.inr (Sum.inl t) : Fin p.N ⊕ (Fin q.N ⊕ Empty)) 1) ((wordExpansion [p, q]).τ x) =
      coeff (Finsupp.single t 1) (q.τ x) := by
  show coeff _ (compExpansion p.τ (compExpansion q.τ (fun f => (C f : MvPowerSeries Empty L))) x) = _
  rw [coeff_compExpansion, sumFinsuppEquivProdFinsupp_single_inr, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, p.id0, coeff_compExpansion, sumFinsuppEquivProdFinsupp_single_inl]
  simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_C]

end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeLogSubmersiveOfLogSubmersive

end DerivationCoeff

section CubeExpansionLinearCoeff

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeLogSubmersiveOfLogSubmersive
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem map_mem_component_sumElim_zero [Fintype ι] (i : K →ₐ[k] K') (v : ι → K') {j j' : ℕ} (G : TorusGrading k K j) (G' : TorusGrading k K' j')
    (σ : Fin j' ≃ Fin j ⊕ ι) (hpc : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e)
    (l : Fin j → ℤ) (f : K) (hf : f ∈ G.pc l) : i f ∈ G'.pc (fun b => Sum.elim l 0 (σ b)) := by
  show i f ∈ (G'.pc (fun b => Sum.elim l 0 (σ b)) : Set K')
  rw [hpc l 0]
  exact ⟨f, hf, by simp⟩

theorem mem_component_sumElim_single [Fintype ι] [DecidableEq ι] (i : K →ₐ[k] K') (v : ι → K') {j j' : ℕ} (G : TorusGrading k K j)
    (G' : TorusGrading k K' j') (σ : Fin j' ≃ Fin j ⊕ ι)
    (hpc : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e) (b : ι) :
    v b ∈ G'.pc (fun c => Sum.elim 0 (Pi.single b 1) (σ c)) := by
  show v b ∈ (G'.pc (fun c => Sum.elim 0 (Pi.single b 1) (σ c)) : Set K')
  rw [hpc 0 (Pi.single b 1)]
  refine ⟨1, G.one, ?_⟩
  rw [Fintype.prod_eq_single b (fun a ha => by simp [Pi.single_apply, ha])]
  simp

theorem coeff_single_expansion_cube_of_isTorusPresentation [Fintype ι] [DecidableEq ι] (i : K →ₐ[k] K') (v : ι → K') {j j' : ℕ} (G : TorusGrading k K j)
    (G' : TorusGrading k K' j') (σ : Fin j' ≃ Fin j ⊕ ι)
    (hpc : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e)
    {tor : LocalPresentation k K} {tor' : LocalPresentation k K'} (hT : IsTorusPresentation G tor) (hT' : IsTorusPresentation G' tor')
    (h : tor.N = j) (h' : tor'.N = j') :
    (∀ t f, coeff (Finsupp.single (Fin.cast h'.symm (σ.symm (Sum.inl (Fin.cast h t)))) 1) (tor'.τ (i f)) =
      i (coeff (Finsupp.single t 1) (tor.τ f))) ∧
    (∀ b f, coeff (Finsupp.single (Fin.cast h'.symm (σ.symm (Sum.inr b))) 1) (tor'.τ (i f)) = 0) ∧
    (∀ b t', coeff (Finsupp.single t' 1) (tor'.τ (v b)) = if σ (Fin.cast h' t') = Sum.inr b then v b else 0) := by
  have hφ : ∀ f, constantCoeff ((tor'.τ.comp (i.restrictScalars (⊥ : Subfield k))) f) = i f :=
    fun f => tor'.id0 (i f)
  refine ⟨fun t => ?_, fun b => ?_, fun b t' => ?_⟩
  · have d1 := coeff_single_isDerivation_of_constantCoeff_eq i (tor'.τ.comp (i.restrictScalars (⊥ : Subfield k))) hφ
      (Fin.cast h'.symm (σ.symm (Sum.inl (Fin.cast h t))))
    have d2 := map_coeff_single_isDerivation_of_constantCoeff_eq_self i tor.τ tor.id0 t
    refine eq_of_isDerivation_of_eq_on_component G i _ _ d1.1 d2.1 d1.2 d2.2 ?_
    intro l f hf
    show coeff _ (tor'.τ (i f)) = _
    rw [coeff_single_expansion_of_isTorusPresentation hT' h' _ (i f) (map_mem_component_sumElim_zero i v G G' σ hpc l f hf), coeff_single_expansion_of_isTorusPresentation hT h l f hf t]
    simp
  · have d1 := coeff_single_isDerivation_of_constantCoeff_eq i (tor'.τ.comp (i.restrictScalars (⊥ : Subfield k))) hφ
      (Fin.cast h'.symm (σ.symm (Sum.inr b)))
    refine eq_of_isDerivation_of_eq_on_component G i _ (fun _ => 0) d1.1 (fun _ _ => by simp) d1.2 (fun _ _ => by simp) ?_
    intro l f hf
    show coeff _ (tor'.τ (i f)) = _
    rw [coeff_single_expansion_of_isTorusPresentation hT' h' _ (i f) (map_mem_component_sumElim_zero i v G G' σ hpc l f hf)]
    simp
  · rw [coeff_single_expansion_of_isTorusPresentation hT' h' _ (v b) (mem_component_sumElim_single i v G G' σ hpc b)]
    rcases hs : σ (Fin.cast h' t') with y | b'
    · simp
    · by_cases hb : b' = b
      · subst hb; simp
      · simp [Pi.single_apply, hb]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeLogSubmersiveOfLogSubmersive

end CubeExpansionLinearCoeff

section LaurentMonomial

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeLogSubmersiveOfLogSubmersive
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  unfold laurentMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2
  funext i
  rw [Pi.add_apply, zpow_add]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by
  unfold laurentMonomial
  simp

theorem laurentMonomial_neg {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e (-a) = (laurentMonomial e a)⁻¹ := by
  have h := laurentMonomial_add e (-a) a
  rw [neg_add_cancel, laurentMonomial_zero] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  rw [sub_eq_add_neg, laurentMonomial_add, laurentMonomial_neg, div_eq_mul_inv]

theorem laurentMonomial_single {r : ℕ} (e : Fin r → Kˣ) (l : Fin r) : laurentMonomial e (Pi.single l 1) = (e l : K) := by
  unfold laurentMonomial
  rw [Fintype.prod_eq_single l (fun a ha => by simp [ha])]
  simp

theorem spanIn_subset (R : Subalgebra k K) {X : Set K} (hX : X ⊆ R) : spanIn R X ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hX hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def]
    exact R.mul_mem a.2 hx

theorem mem_spanIn_singleton {R : Subalgebra k K} {m x : K} : x ∈ spanIn R {m} ↔ ∃ r ∈ R, x = r * m := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem mem_monomials_of_pow_mem_spanIn {π : IdealSheaf k K} {R : Subalgebra k K} {G m : K} (hπ : π R = spanIn R {G}) (hG : G ∈ R)
    (hm : m ∈ R) (hm0 : m ≠ 0) (n : ℕ) (hn : G ^ n ∈ spanIn R {m}) : m ∈ monomials π R := by
  refine ⟨hm, hm0, fun f hf => ?_⟩
  rw [hπ, mem_spanIn_singleton] at hf
  obtain ⟨r, hr, rfl⟩ := hf
  obtain ⟨s, hs, hs'⟩ := mem_spanIn_singleton.mp hn
  refine ⟨R.mul_mem hr hG, n, mem_spanIn_singleton.mpr ⟨r ^ n * s, R.mul_mem (R.pow_mem hr n) hs, ?_⟩⟩
  rw [mul_pow, hs']
  ring

theorem exists_sub_of_mem_closure {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (x : Fin r → ℤ)
    (hx : x ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ))) : ∃ b ∈ Q, ∃ b' ∈ Q, x = b - b' := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, Q.zero_mem, by simp⟩
  | zero => exact ⟨0, Q.zero_mem, 0, Q.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, b', hb', rfl⟩ := hx
    obtain ⟨c, hc, c', hc', rfl⟩ := hy
    exact ⟨b + c, Q.add_mem hb hc, b' + c', Q.add_mem hb' hc', by abel⟩
  | neg x _ hx =>
    obtain ⟨b, hb, b', hb', rfl⟩ := hx
    exact ⟨b', hb', b, hb, by abel⟩

theorem hasCoeffsIn_wordExpansion_singleton (q : LocalPresentation k K) (S : Set K) (h0 : (0 : K) ∈ S) (f : K) (hf : HasCoeffsIn S (q.τ f)) :
    HasCoeffsIn S ((wordExpansion [q]).τ f) := by
  have key : ∀ d' : Fin q.N ⊕ Empty →₀ ℕ,
      coeff d' (compExpansion q.τ (fun f => (C f : MvPowerSeries Empty K)) f) ∈ S := by
    intro d'
    rw [coeff_compExpansion, MvPowerSeries.coeff_C]
    split_ifs
    · exact hf _
    · rw [map_zero, map_zero]
      exact h0
  exact key

end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem map_mem_monomials (i : K →ₐ[k] K') {π : IdealSheaf k K} {π' : IdealSheaf k K'} {R : Subalgebra k K} {R' : Subalgebra k K'}
    {g m : K} (hπ : π R = spanIn R {g}) (hπ' : π' R' = spanIn R' {i g}) (hle : R.map i ≤ R') (hg : g ∈ R)
    (hm : m ∈ monomials π R) : i m ∈ monomials π' R' := by
  have hgπ : g ∈ π R := by
    rw [hπ]
    exact Submodule.subset_span rfl
  obtain ⟨-, n, hn⟩ := hm.2.2 hgπ
  obtain ⟨s, hs, hs'⟩ := mem_spanIn_singleton.mp hn
  refine mem_monomials_of_pow_mem_spanIn hπ' (hle ⟨g, hg, rfl⟩) (hle ⟨m, hm.1, rfl⟩) ?_ n
    (mem_spanIn_singleton.mpr ⟨i s, hle ⟨s, hs, rfl⟩, by rw [← map_pow, hs', map_mul]⟩)
  intro h0
  exact hm.2.1 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)

end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeLogSubmersiveOfLogSubmersive

end LaurentMonomial

section WordExpansionMap

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeLogSubmersiveOfLogSubmersive
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem coeff_single_expansion_map_of_induces (i : K →ₐ[k] K') (v : ι → K') {q : LocalPresentation k K} {q' : LocalPresentation k K'} (hInd : InducesFixingVariables i v q q')
    (hq : q'.N = q.N) (t : Fin q.N) (f : K) :
    coeff (Finsupp.single (Fin.cast hq.symm t) 1) (q'.τ (i f)) = i (coeff (Finsupp.single t 1) (q.τ f)) := by
  obtain ⟨hq0, -, -, hc⟩ := hInd.1
  obtain ⟨hf, e⟩ := hc ⟨f, trivial⟩ (Finsupp.single (Fin.cast hq.symm t) 1)
  simp only [AlgHom.comp_apply, Subalgebra.coe_val, Finsupp.equivMapDomain_single] at e
  rw [e]
  have : (finCongr hq0) (Fin.cast hq.symm t) = t := by ext; simp
  rw [this]

def wordVarMap {j j' : ℕ} (σ : Fin j' ≃ Fin j ⊕ ι) {N N' M M' : ℕ} (h : N = j) (h' : N' = j') (hq : M' = M) :
    Fin N ⊕ (Fin M ⊕ Empty) → Fin N' ⊕ (Fin M' ⊕ Empty) :=
  Sum.elim (fun t => Sum.inl (Fin.cast h'.symm (σ.symm (Sum.inl (Fin.cast h t)))))
    (Sum.elim (fun t => Sum.inr (Sum.inl (Fin.cast hq.symm t))) (fun e => e.elim))

def torusVarOfCubeVar {j j' : ℕ} (σ : Fin j' ≃ Fin j ⊕ ι) {N' M' : ℕ} (h' : N' = j') (b : ι) : Fin N' ⊕ (Fin M' ⊕ Empty) :=
  Sum.inl (Fin.cast h'.symm (σ.symm (Sum.inr b)))

theorem coeff_wordExpansion_map_of_induces [Fintype ι] [DecidableEq ι] (i : K →ₐ[k] K') (v : ι → K') {j j' : ℕ} (G : TorusGrading k K j)
    (G' : TorusGrading k K' j') (σ : Fin j' ≃ Fin j ⊕ ι)
    (hpc : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e)
    {tor q : LocalPresentation k K} {tor' q' : LocalPresentation k K'} (hT : IsTorusPresentation G tor) (hT' : IsTorusPresentation G' tor')
    (hInd : InducesFixingVariables i v q q') (h : tor.N = j) (h' : tor'.N = j') (hq : q'.N = q.N) :
    (∀ u f, coeff (Finsupp.single (wordVarMap σ h h' hq u) 1) ((wordExpansion [tor', q']).τ (i f)) =
      i (coeff (Finsupp.single u 1) ((wordExpansion [tor, q]).τ f))) ∧
    (∀ b f, coeff (Finsupp.single (torusVarOfCubeVar (M' := q'.N) σ h' b) 1) ((wordExpansion [tor', q']).τ (i f)) = 0) ∧
    (∀ b u, coeff (Finsupp.single (wordVarMap σ h h' hq u) 1) ((wordExpansion [tor', q']).τ (v b)) = 0) ∧
    (∀ b b', coeff (Finsupp.single (torusVarOfCubeVar (M' := q'.N) σ h' b') 1) ((wordExpansion [tor', q']).τ (v b)) =
      if b = b' then v b else 0) := by
  obtain ⟨c1, c2, c3⟩ := coeff_single_expansion_cube_of_isTorusPresentation i v G G' σ hpc hT hT' h h'
  refine ⟨fun u f => ?_, fun b f => ?_, fun b u => ?_, fun b b' => ?_⟩
  · rcases u with t | t | e
    · exact (coeff_single_inl_wordExpansion_pair tor' q' _ (i f)).trans ((c1 t f).trans (congrArg i (coeff_single_inl_wordExpansion_pair tor q t f).symm))
    · exact (coeff_single_inr_wordExpansion_pair tor' q' _ (i f)).trans ((coeff_single_expansion_map_of_induces i v hInd hq t f).trans (congrArg i (coeff_single_inr_wordExpansion_pair tor q t f).symm))
    · exact e.elim
  · exact (coeff_single_inl_wordExpansion_pair tor' q' _ (i f)).trans (c2 b f)
  · rcases u with t | t | e
    · refine (coeff_single_inl_wordExpansion_pair tor' q' _ (v b)).trans ?_
      rw [c3]; simp
    · refine (coeff_single_inr_wordExpansion_pair tor' q' _ (v b)).trans ?_
      rw [hInd.2 b, MvPowerSeries.coeff_C]; simp
    · exact e.elim
  · refine (coeff_single_inl_wordExpansion_pair tor' q' _ (v b)).trans ?_
    rw [c3]
    by_cases hb : b = b'
    · subst hb; simp
    · simp [hb, Ne.symm hb]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeLogSubmersiveOfLogSubmersive

end WordExpansionMap

end WordExpansionMap

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeLogSubmersiveOfLogSubmersive
universe u

theorem cubeLogJacobianUnit_of_monomialsMemMono (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hSubm : LogSubmersiveOfLogJacobianUnit k) (hA : PowerSeriesMapProperties k) (hK : PreservationProperties k)
    (hMonomialsMemMono : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.MonomialsMemMono k) (hB : SubalgebraSpecProperties k) (hNF : NormalizationFinite k) : CubeLogSubmersiveOfLogSubmersive k := by
  classical
  intro K K' _ _ _ _ i ι _ v N j j' Gr Gr' σ R R' π π' g tor q tor' q' hQ hpc hT hT' hInd hR hgR hg0 hπ
    hR'sp hdom hπ' hgood hKt hKq hrad hLS
  obtain ⟨c, a, hdet⟩ := hLS
  obtain ⟨h, -⟩ := hT.2.2
  obtain ⟨h', -⟩ := hT'.2.2
  obtain ⟨hq, -⟩ := hInd.1
  obtain ⟨τ', hτ', hmv'⟩ := hA.word_hom [tor', q']
  have hle : R.map i ≤ R' := hdom.1
  have hgR' : i g ∈ R' := hle ⟨g, hgR, rfl⟩
  have hsub' : π' R' ⊆ R' := by
    rw [hπ']; exact spanIn_subset R' (by simpa using hgR')
  have hsub : π R ⊆ R := by
    rw [hπ]; exact spanIn_subset R (by simpa using hgR)
  have hig0 : i g ≠ 0 := fun h0 => hg0 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)
  have hnz : ∃ f ∈ π' R', f ≠ 0 := ⟨i g, by rw [hπ']; exact Submodule.subset_span rfl, hig0⟩
  have hCR' : cubeChartOfGenerator i R g v N ≤ R' := (hB.spec_iff.mp hR'sp).2.1
  have hvR : ∀ b, v b ∈ R' := fun b =>
    hCR' (le_normalization _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨b, rfl⟩))))
  have hwR : ∀ b, i g ^ N b / v b ∈ R' := fun b =>
    hCR' (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)))
  have hv0 : ∀ b, v b ≠ 0 := fun b => hQ.2.1.ne_zero b
  have hvM : ∀ b, v b ∈ monomials π' R' := fun b =>
    mem_monomials_of_pow_mem_spanIn hπ' hgR' (hvR b) (hv0 b) (N b)
      (mem_spanIn_singleton.mpr ⟨_, hwR b, (div_mul_cancel₀ _ (hv0 b)).symm⟩)
  have h1M : (1 : K') ∈ monomials π' R' :=
    mem_monomials_of_pow_mem_spanIn hπ' hgR' R'.one_mem one_ne_zero 1 (mem_spanIn_singleton.mpr ⟨i g, hgR', by ring⟩)
  have heM : ∀ l, ∃ m ∈ monomials π' R', ∃ m' ∈ monomials π' R', i (c.e l : K) = m / m' := by
    intro l
    obtain ⟨b, hb, b', hb', hbb⟩ := exists_sub_of_mem_closure c.Q (Pi.single l 1) (by rw [c.gen]; trivial)
    have hm := (hMonomialsMemMono K π R hR hsub c b hb).1
    have hm' := (hMonomialsMemMono K π R hR hsub c b' hb').1
    refine ⟨_, map_mem_monomials i hπ hπ' hle hgR hm, _, map_mem_monomials i hπ hπ' hle hgR hm', ?_⟩
    rw [← map_div₀, ← laurentMonomial_sub, ← hbb, laurentMonomial_single]
  have hyR : ∀ l, c.y l ∈ R := by
    intro l
    have : c.y l ∈ nonUnitsIn R := by rw [c.maxl]; exact Submodule.subset_span (Or.inr ⟨l, rfl⟩)
    exact this.1
  have hWR : ∀ l, c.W l ∈ R := by
    intro l
    have := (Desingularization.LogResolution.FFiniteRings.PDegree.isUnitIn_aeval_X_of_isResiduePBasisLift c.dim.1 c.res l).1
    simpa using this
  have hIsPt : IsPoint R' := isPoint_of_mem_spec_cubeChartOfGenerator hB hNF i v N hQ g hR hR'sp hdom
  have htr : HasPDegree (ringExpChar K') K' (Fintype.card ((Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ⊕ ι)) := by
    haveI := essFiniteType_of_isPoint hB hR
    haveI := essFiniteType_of_isPoint hB hIsPt
    have e1 : Algebra.trdeg k K' = ((Fintype.card ι : ℕ) : Cardinal.{u}) + Algebra.trdeg k K := by
      rw [trdeg_eq_add_card_of_algebraicIndependent i v hQ.2.1 hQ.2.2, add_comm]
    have h1 := ((pDegreeEqTrdegAddPDegree k).hasPDegree_add_iff_of_trdeg_eq_add (K := K') (K' := K) (n := c.r + c.c + c.d) e1).2 c.dim
    have hc : Fintype.card ((Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ⊕ ι) = Fintype.card ι + (c.r + c.c + c.d) := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    rw [hc]; exact h1
  have hkeep : Preserves τ' R' := by
    have := hA.word_keeps [tor', q'] (S := (R' : Set K')) R'.zero_mem (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      exacts [hKt, hKq])
    intro f hf; rw [hτ']; exact this f hf
  have hradτ : ∀ f ∈ π' R', HasCoeffsIn (radicalIn R' (π' R')) (τ' f) := by
    have hkr := hK.krad tor'.τ hKt hsub' (fun f hf => (hrad f hf).1)
    have h0r : (0 : K') ∈ radicalIn R' (π' R') :=
      ⟨R'.zero_mem, 1, by rw [pow_one]; exact (Submodule.span R' _).zero_mem⟩
    intro f hf
    rw [hτ']
    have hw := hasCoeffsIn_wordExpansion_singleton q' _ h0r f (hrad f hf).2
    have key : ∀ d' : Fin tor'.N ⊕ (wordExpansion [q']).σ →₀ ℕ,
        coeff d' (compExpansion tor'.τ (wordExpansion [q']).τ f) ∈ radicalIn R' (π' R') := by
      intro d'
      rw [coeff_compExpansion]
      exact hkr _ (hw _) _
    exact key
  let x : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ⊕ ι → K' :=
    Sum.elim (Sum.elim (fun l => i (c.e l : K)) (Sum.elim (fun l => i (c.y l)) (fun l => i (c.W l)))) v
  let ε : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ⊕ ι → Bool :=
    Sum.elim (Sum.elim (fun _ => true) (fun _ => false)) (fun _ => true)
  let a' : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ⊕ ι → (wordExpansion [tor', q']).σ :=
    Sum.elim (fun l => wordVarMap σ h h' hq (a l)) (fun b => torusVarOfCubeVar (M' := q'.N) σ h' b)
  have hx : ∀ r, if ε r then ∃ m ∈ monomials π' R', ∃ m' ∈ monomials π' R', x r = m / m' else x r ∈ R' := by
    rintro ((l | l | l) | b)
    · simpa [ε, x] using heM l
    · simpa [ε, x] using hle ⟨_, hyR l, rfl⟩
    · simpa [ε, x] using hle ⟨_, hWR l, rfl⟩
    · simp only [ε, x, Sum.elim_inr, if_true]
      exact ⟨v b, hvM b, 1, h1M, by rw [div_one]⟩
  have ha'1 : ∀ l, a' (Sum.inl l) = wordVarMap σ h h' hq (a l) := fun _ => rfl
  have ha'2 : ∀ b, a' (Sum.inr b) = torusVarOfCubeVar (M' := q'.N) σ h' b := fun _ => rfl
  have WL := coeff_wordExpansion_map_of_induces i v Gr Gr' σ hpc hT hT' hInd h h' hq
  have W1 : ∀ (u : (wordExpansion [tor, q]).σ) (f : K),
      coeff (Finsupp.single (wordVarMap σ h h' hq u : (wordExpansion [tor', q']).σ) 1) ((wordExpansion [tor', q']).τ (i f)) =
        i (coeff (Finsupp.single u 1) ((wordExpansion [tor, q]).τ f)) := WL.1
  have W2 : ∀ (b : ι) (f : K),
      coeff (Finsupp.single (torusVarOfCubeVar (M' := q'.N) σ h' b : (wordExpansion [tor', q']).σ) 1) ((wordExpansion [tor', q']).τ (i f)) = 0 :=
    WL.2.1
  have W3 : ∀ (b : ι) (u : (wordExpansion [tor, q]).σ),
      coeff (Finsupp.single (wordVarMap σ h h' hq u : (wordExpansion [tor', q']).σ) 1) ((wordExpansion [tor', q']).τ (v b)) = 0 :=
    WL.2.2.1
  have W4 : ∀ (b b' : ι),
      coeff (Finsupp.single (torusVarOfCubeVar (M' := q'.N) σ h' b' : (wordExpansion [tor', q']).σ) 1) ((wordExpansion [tor', q']).τ (v b)) =
        if b = b' then v b else 0 := WL.2.2.2
  set M := (Matrix.of fun r l => coeff (Finsupp.single (a l) 1)
    (Sum.elim (fun r => C ((c.e r : K)⁻¹) * (wordExpansion [tor, q]).τ (c.e r))
      (Sum.elim (fun r => (wordExpansion [tor, q]).τ (c.y r)) (fun r => (wordExpansion [tor, q]).τ (c.W r))) r)) with hM
  have hmat : (Matrix.of fun r l => coeff (Finsupp.single (a' l) 1)
      (if ε r then C (x r)⁻¹ * τ' (x r) else τ' (x r))) = Matrix.fromBlocks (M.map i) 0 0 1 := by
    ext r l
    rcases r with (r | r | r) | b <;> rcases l with l | b'
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W1 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W2 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W1 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W2 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W1 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W2 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W3 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;>
      exact (congrArg (fun z => (v b)⁻¹ * z) (W4 b b')).trans (by split_ifs <;> simp [hv0 b])
  have hdetU : IsUnitIn R' (Matrix.of fun r l => coeff (Finsupp.single (a' l) 1)
      (if ε r then C (x r)⁻¹ * τ' (x r) else τ' (x r))).det := by
    rw [hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    have e : (M.map i).det = i M.det := by
      rw [← AlgHom.coe_toRingHom, RingHom.map_det]; rfl
    rw [e]
    exact isUnitIn_mono hle (isUnitIn_map i hdet)
  exact hSubm π' R' (wordExpansion [tor', q']) τ' x ε a' hIsPt hgood hsub' hnz hτ' hmv' hkeep hradτ htr hx hdetU

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
