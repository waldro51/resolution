module

public import Desingularization.LogResolution.IsometricExtensions.VariableSubsetPowExpansion
public import Desingularization.LogResolution.IsometricExtensions.ResidueFieldCardinalityIsometry
public import Mathlib.RingTheory.MvPowerSeries.Rename

@[expose] public section

section HomogeneousFiberSystem

section FormalPartialDerivative

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem

section
variable {σ : Type} {R : Type u} [NormedField R]

lemma formalPartialDeriv_eq_pderiv (b : σ) (f : MvPowerSeries σ R) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f = pderiv (R := R) b f := by
  ext n
  rw [coeff_formalPartialDeriv, coeff_pderiv]
  push_cast; ring

lemma formalPartialDeriv_add (b : σ) (f g : MvPowerSeries σ R) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (f + g) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f + Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b g := by
  simp only [formalPartialDeriv_eq_pderiv, map_add]

lemma formalPartialDeriv_mul (b : σ) (f g : MvPowerSeries σ R) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (f * g) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f * g + f * Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b g := by
  simp only [formalPartialDeriv_eq_pderiv, Derivation.leibniz, smul_eq_mul]; ring

lemma formalPartialDeriv_one (b : σ) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (1 : MvPowerSeries σ R) = 0 := by
  rw [formalPartialDeriv_eq_pderiv, pderiv_one]

lemma formalPartialDeriv_X [DecidableEq σ] (b l : σ) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (X l : MvPowerSeries σ R) = if l = b then 1 else 0 := by
  rw [formalPartialDeriv_eq_pderiv, pderiv_X]
  split_ifs <;> simp_all

lemma coeff_single_one_mul (b : σ) (f g : MvPowerSeries σ R) :
    coeff (Finsupp.single b 1) (f * g) =
      coeff (Finsupp.single b 1) f * constantCoeff g + constantCoeff f * coeff (Finsupp.single b 1) g := by
  rw [← constantCoeff_formalPartialDeriv, formalPartialDeriv_mul, map_add, map_mul, map_mul, constantCoeff_formalPartialDeriv, constantCoeff_formalPartialDeriv]

lemma coeff_single_one_pow_char_eq_zero (p : ℕ) [CharP R p] [Fact p.Prime] (b : σ) (g : MvPowerSeries σ R) :
    coeff (Finsupp.single b 1) (g ^ p) = 0 := by
  have := coeff_pow_expChar_pow_eq_zero_of_not_dvd p g 1 (K := Finsupp.single b 1) (i := b)
    (by rw [pow_one, Finsupp.single_eq_same]; exact Nat.Prime.not_dvd_one (Fact.out))
  rwa [pow_one] at this

lemma formalPartialDeriv_pow_char (p : ℕ) [CharP R p] [Fact p.Prime] (b : σ) (g : MvPowerSeries σ R) :
    Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (g ^ p) = 0 := by
  ext I
  rw [coeff_formalPartialDeriv, map_zero]
  by_cases h : p ∣ I b + 1
  · rw [(CharP.cast_eq_zero_iff R p _).2 h, zero_mul]
  · have := coeff_pow_expChar_pow_eq_zero_of_not_dvd p g 1 (K := I + Finsupp.single b 1) (i := b)
      (by rw [pow_one, Finsupp.add_apply, Finsupp.single_eq_same]; exact h)
    rw [pow_one] at this
    rw [this, mul_zero]

end

end Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem

end FormalPartialDerivative

section TaylorMapPartialDerivative

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}
  {O : Subalgebra P (MvPowerSeries (Fin m) P)} {E : Type u} [NormedField E] [IsUltrametricDist E]
  {m' : ℕ} {T : E →+* MvPowerSeries (Fin m ⊕ Fin m') E}

lemma not_pow_dvd_self {p n : ℕ} (hp : 2 ≤ p) (hn : n ≠ 0) : ¬ p ^ n ∣ n := by
  intro hd
  have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
  have h2 : n < p ^ n := Nat.lt_pow_self (by omega)
  omega

lemma isTaylorMap_apply_algebraMap (p : ℕ) [Fact p.Prime] [CharP E p] [IsAlgClosed P] (ψ : O →+* E) {u : Fin m ⊕ Fin m' → E}
    (hT : IsTaylorMap u T) (c : P) : T (ψ (algebraMap P O c)) = C (ψ (algebraMap P O c)) := by
  classical
  have hp : p.Prime := Fact.out
  have : ExpChar E p := ExpChar.prime hp
  ext K
  by_cases hK : K = 0
  · subst hK
    rw [coeff_zero_eq_constantCoeff_apply, hT.const, coeff_zero_C]
  · obtain ⟨i, hi⟩ : ∃ i, K i ≠ 0 := by
      by_contra h; push Not at h; exact hK (Finsupp.ext h)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos hp.pos (K i))
    have h1 : algebraMap P O c = (algebraMap P O r) ^ p ^ (K i) := by rw [← map_pow, hr]
    rw [coeff_C, if_neg hK, h1, map_pow, map_pow,
      coeff_pow_expChar_pow_eq_zero_of_not_dvd p _ (K i) (i := i) (not_pow_dvd_self hp.two_le hi)]

lemma varsSubset_range_inl_isTaylorMap (p : ℕ) [Fact p.Prime] [CharP P p] [CharP E p] [IsAlgClosed P]
    (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hX : ∀ l, X l ∈ O) (ψ : O →+* E) (z' : Fin m' → E)
    (hT : IsTaylorMap (Sum.elim (fun l => ψ ⟨X l, hX l⟩) z') T) (f : O) :
    Desingularization.NonarchimedeanAnalysis.VarsSubset (Set.range Sum.inl) (T (ψ f)) := by
  classical
  have hp : p.Prime := Fact.out
  have : ExpChar E p := ExpChar.prime hp
  have : ExpChar P p := ExpChar.prime hp
  refine varsSubset_of_forall_eq_sum_mul_pow p hp.two_le _ fun N => ?_
  obtain ⟨c, hc, hfc⟩ := exists_sum_monomial_mul_pow_expChar_pow p N ((hO f).1 f.2)
  refine ⟨Fin m → Fin (p ^ N), Finset.univ,
    fun I => T (ψ (∏ l, (⟨X l, hX l⟩ : O) ^ (I l : ℕ))),
    fun I => T (ψ ⟨c I, (hO _).2 (hc I)⟩), fun I => ?_, ?_⟩
  · dsimp only
    rw [map_prod, map_prod]
    refine varsSubset_prod _ _ fun l _ => ?_
    rw [map_pow, map_pow]
    refine varsSubset_pow ?_ _
    have := hT.gen (Sum.inl l)
    simp only [Sum.elim_inl] at this
    rw [this]
    exact varsSubset_add (varsSubset_C _) (varsSubset_X ⟨l, rfl⟩)
  · have hf' : f = ∑ I, (∏ l, (⟨X l, hX l⟩ : O) ^ (I l : ℕ)) * ⟨c I, (hO _).2 (hc I)⟩ ^ p ^ N := by
      apply Subtype.ext
      rw [hfc]
      push_cast
      rfl
    conv_lhs => rw [hf']
    simp only [map_sum, map_mul, map_pow]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}
  {O : Subalgebra P (MvPowerSeries (Fin m) P)} {E : Type u} [NormedField E] [IsUltrametricDist E]
  {m' : ℕ} {T : E →+* MvPowerSeries (Fin m ⊕ Fin m') E}

noncomputable def pderivAddHom (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (b : Fin m) : O →+ O where
  toFun f := ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (f : MvPowerSeries (Fin m) P), (hO _).2 (hasBoundedCoeffs_formalPartialDeriv b ((hO f).1 f.2))⟩
  map_zero' := Subtype.ext (by
    show Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (0 : MvPowerSeries (Fin m) P) = 0
    ext I; rw [coeff_formalPartialDeriv]; simp)
  map_add' f g := Subtype.ext (formalPartialDeriv_add b (f : MvPowerSeries (Fin m) P) g)

lemma coe_pderivAddHom (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (b : Fin m) (f : O) :
    (pderivAddHom hO b f : MvPowerSeries (Fin m) P) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (f : MvPowerSeries (Fin m) P) := rfl

lemma eq_pow_of_leibniz (ψ : O →+* E) {Δ₁ Δ₂ : O → E}
    (h₁ : ∀ f g, Δ₁ (f * g) = Δ₁ f * ψ g + ψ f * Δ₁ g)
    (h₂ : ∀ f g, Δ₂ (f * g) = Δ₂ f * ψ g + ψ f * Δ₂ g) (h1 : Δ₁ 1 = Δ₂ 1) {y : O}
    (hy : Δ₁ y = Δ₂ y) (n : ℕ) : Δ₁ (y ^ n) = Δ₂ (y ^ n) := by
  induction n with
  | zero => rw [pow_zero, h1]
  | succ n ih => rw [pow_succ, h₁, h₂, ih, hy]

lemma eq_prod_pow_of_leibniz (ψ : O →+* E) {Δ₁ Δ₂ : O → E}
    (h₁ : ∀ f g, Δ₁ (f * g) = Δ₁ f * ψ g + ψ f * Δ₁ g)
    (h₂ : ∀ f g, Δ₂ (f * g) = Δ₂ f * ψ g + ψ f * Δ₂ g) (h1 : Δ₁ 1 = Δ₂ 1) {x : Fin m → O}
    (hx : ∀ l, Δ₁ (x l) = Δ₂ (x l)) (n : Fin m → ℕ) (s : Finset (Fin m)) :
    Δ₁ (∏ l ∈ s, x l ^ n l) = Δ₂ (∏ l ∈ s, x l ^ n l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, h1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, h₁, h₂, ih, eq_pow_of_leibniz ψ h₁ h₂ h1 (hx a)]

theorem coeff_single_inl_isTaylorMap_eq_pderivAddHom (p : ℕ) [Fact p.Prime] [CharP P p] [CharP E p] [IsAlgClosed P]
    (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hX : ∀ l, X l ∈ O) (ψ : O →+* E) (z' : Fin m' → E)
    (hT : IsTaylorMap (Sum.elim (fun l => ψ ⟨X l, hX l⟩) z') T) (b : Fin m) (f : O) :
    coeff (Finsupp.single (Sum.inl b) 1) (T (ψ f)) = ψ (pderivAddHom hO b f) := by
  classical
  have hp : p.Prime := Fact.out
  have : ExpChar P p := ExpChar.prime hp
  let D : O →+ E := ((coeff (Finsupp.single (Sum.inl b) 1) : MvPowerSeries (Fin m ⊕ Fin m') E →ₗ[E] E).toAddMonoidHom.comp
    T.toAddMonoidHom).comp ψ.toAddMonoidHom
  let D₂ : O →+ E := ψ.toAddMonoidHom.comp (pderivAddHom hO b)
  have hD : ∀ f, D f = coeff (Finsupp.single (Sum.inl b) 1) (T (ψ f)) := fun f => rfl
  have hD₂ : ∀ f, D₂ f = ψ (pderivAddHom hO b f) := fun f => rfl
  have hL1 : ∀ f g, D (f * g) = D f * ψ g + ψ f * D g := by
    intro f g; simp only [hD, map_mul]; rw [coeff_single_one_mul, hT.const, hT.const]
  have hL2 : ∀ f g, D₂ (f * g) = D₂ f * ψ g + ψ f * D₂ g := by
    intro f g
    simp only [hD₂]
    have : pderivAddHom hO b (f * g) = pderivAddHom hO b f * g + f * pderivAddHom hO b g :=
      Subtype.ext (formalPartialDeriv_mul b (f : MvPowerSeries (Fin m) P) g)
    rw [this, map_add, map_mul, map_mul]
  have h1 : D 1 = D₂ 1 := by
    rw [hD, hD₂, map_one, map_one]
    have : pderivAddHom hO b 1 = 0 := Subtype.ext (formalPartialDeriv_one b)
    rw [this, map_zero, coeff_one, if_neg]
    exact Finsupp.single_ne_zero.2 one_ne_zero
  have hx : ∀ l, D ⟨X l, hX l⟩ = D₂ ⟨X l, hX l⟩ := by
    intro l
    rw [hD, hD₂]
    have hg := hT.gen (Sum.inl l)
    simp only [Sum.elim_inl] at hg
    rw [hg, map_add, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), zero_add, coeff_X]
    have : pderivAddHom hO b ⟨X l, hX l⟩ = if l = b then 1 else 0 := by
      apply Subtype.ext
      rw [coe_pderivAddHom, formalPartialDeriv_X]
      split_ifs <;> rfl
    rw [this]
    by_cases hlb : l = b
    · subst hlb; simp
    · rw [if_neg hlb, if_neg, map_zero]
      intro h
      exact hlb (Sum.inl_injective (Finsupp.single_left_injective one_ne_zero h)).symm
  have hpow1 : ∀ g : O, D (g ^ p) = 0 := by
    intro g; rw [hD, map_pow, map_pow]; exact coeff_single_one_pow_char_eq_zero p _ _
  have hpow2 : ∀ g : O, D₂ (g ^ p) = 0 := by
    intro g; rw [hD₂]
    have : pderivAddHom hO b (g ^ p) = 0 := Subtype.ext (by
      rw [coe_pderivAddHom]; push_cast; exact formalPartialDeriv_pow_char p b _)
    rw [this, map_zero]
  obtain ⟨c, hc, hfc⟩ := exists_sum_monomial_mul_pow_expChar_pow p 1 ((hO f).1 f.2)
  simp only [pow_one] at hfc
  have hf' : f = ∑ I, (∏ l, (⟨X l, hX l⟩ : O) ^ (I l : ℕ)) * ⟨c I, (hO _).2 (hc I)⟩ ^ p := by
    apply Subtype.ext
    rw [hfc]
    push_cast
    rfl
  rw [← hD, ← hD₂, hf', map_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [hL1, hL2, hpow1, hpow2, eq_prod_pow_of_leibniz ψ hL1 hL2 h1 hx]

end

end Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem

end TaylorMapPartialDerivative

section HomogeneousFiberSystem

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem

universe u

namespace Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem

lemma hasBoundedCoeffs_jacobian {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hF : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F x)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) := by
  let M : Matrix (Fin j) (Fin j) (boundedSubring (Fin j) P) :=
    Matrix.of fun x b => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (F x), hasBoundedCoeffs_formalPartialDeriv b (hF x)⟩
  have h1 : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F = (boundedSubring (Fin j) P).subtype M.det := by
    rw [RingHom.map_det]; rfl
  rw [h1]; exact (M.det).2

theorem fiberSystemHomogeneous_of_baseChangeAndVolume {k : Type u} [Field k] {p : ℕ} (hV : FiberSystemBaseChangeAndVolume k p) (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) :
    FiberSystemHomogeneous k := by
  intro L P _ _ _ _ _ m B y η Ψ hP hsep hF hSm
  have : CompleteSpace P := completeSpace_of_sphericallyComplete hP.sph
  have hC : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun a => Ψ (y a)) := by
    refine ⟨by rw [constantCoeff_jacobian]; exact hF.et, fun I => ?_⟩
    rw [constantCoeff_jacobian]
    exact norm_coeff_le_of_norm_evalTsum_le hP (hasBoundedCoeffs_jacobian fun x => hasBoundedCoeffs_of_isContractingPolydisc hF.ctr _)
      (fun a ha => (norm_jacobian_le_and_exists_recentered_isFiberSystem hV hL hP hsep hF hSm a ha).1) I
  refine ⟨hC, fun a ha => ?_⟩
  apply (norm_jacobian_le_and_exists_recentered_isFiberSystem hV hL hP hsep hF hSm a ha).2
  rw [norm_evalTsum_of_hasConstantNorm hC ha, constantCoeff_jacobian]

end Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem

end HomogeneousFiberSystem

end HomogeneousFiberSystem

section GenericTaylorFiberSystem

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem

lemma coe_algebraMap_subalgebra {P : Type u} [NormedField P] {m : ℕ}
    (O : Subalgebra P (MvPowerSeries (Fin m) P)) (c : P) :
    ((algebraMap P O c : O) : MvPowerSeries (Fin m) P) = C c := by
  rw [Subalgebra.coe_algebraMap, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]

lemma supNorm_eq_of_isContractingPolydisc {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L]
    [NormedField P] [IsUltrametricDist P] [Algebra k P] {m : ℕ} {B : IntermediateField k L} {η : L →ₐ[k] P}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsContractingPolydisc B η Ψ) (h : L) : Desingularization.NonarchimedeanAnalysis.supNorm (Ψ h) = ‖η h‖ := by
  refine le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (hΨ.contr h)) ?_
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isContractingPolydisc hΨ h) 0
  rwa [coeff_zero_eq_constantCoeff_apply, hΨ.const] at this

lemma supNorm_eq_norm_constantCoeff_of_hasConstantNorm {j : ℕ} {P : Type u} [NormedField P] {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) :
    Desingularization.NonarchimedeanAnalysis.supNorm f = ‖constantCoeff f‖ := by
  refine le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) hf.2) ?_
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm ⟨_, hf.2⟩ 0
  rwa [coeff_zero_eq_constantCoeff_apply] at this

theorem genericTaylorFiberSystem_of_baseChangeAndVolume {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hV : FiberSystemBaseChangeAndVolume k p)
    (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) : GenericTaylorFiberSystem k p := by
  intro L P _ _ _ _ _ m B y η Ψ hP hsep hF hSm O hO hΨ hX E _ _ ψ m' z' T hψ hPB hT
  have : IsAlgClosed P := hP.ac
  have : CompleteSpace P := completeSpace_of_sphericallyComplete hP.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP E p :=
    charP_of_injective_ringHom (((ψ.comp (algebraMap P O)).comp (algebraMap k P)).injective) p
  refine ⟨fun f => varsSubset_range_inl_isTaylorMap p hO hX ψ z' hT f, fun h => ?_, ?_⟩
  · rw [hψ]; exact supNorm_eq_of_isContractingPolydisc hF.ctr h
  intro Q _ _ _ ξ i g hQ hξ hg hξi hgη
  have hi : IsIsometric i := fun c => by
    rw [← hξi, hξ, hψ, coe_algebraMap_subalgebra, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]
  let i' : P →ₐ[k] Q := (g : Q →ₐ[k] Q).comp i
  have hi' : IsIsometric i' := fun c => by
    show ‖g (i c)‖ = ‖c‖; rw [hg, hi]
  obtain ⟨Ψ'', hΨ'', hfib''⟩ := (hV L P m B y η Ψ hP hsep hF hSm).1 Q i' hi'
  let ΨO : L →+* O := (Ψ : L →+* MvPowerSeries (Fin m) P).codRestrict O.toSubsemiring hΨ
  let R : L →+* MvPowerSeries (Fin m) Q := (map ξ).comp
    (((killCompl (R := E) (Function.Embedding.inl (α := Fin m) (β := Fin m'))).toRingHom).comp
      (T.comp (ψ.comp ΨO)))
  have hR : ∀ h, R h = map ξ (killCompl Function.Embedding.inl (T (ψ ⟨Ψ h, hΨ h⟩))) :=
    fun h => rfl
  have hcomm : ∀ c : k, (⟨Ψ (algebraMap k L c), hΨ _⟩ : O) = algebraMap P O (algebraMap k P c) :=
    fun c => Subtype.ext (by
      rw [coe_algebraMap_subalgebra]; show Ψ (algebraMap k L c) = _; rw [AlgHom.commutes, algebraMap_mvPowerSeries_apply])
  let Ψ₁ : L →ₐ[k] MvPowerSeries (Fin m) Q :=
    { R with
      commutes' := fun c => by
        show R (algebraMap k L c) = _
        rw [hR, hcomm c, isTaylorMap_apply_algebraMap p ψ hT, killCompl_C, map_C, hξi, AlgHom.commutes,
          algebraMap_mvPowerSeries_apply] }
  have hΨ₁ : ∀ h, Ψ₁ h = map ξ (killCompl Function.Embedding.inl (T (ψ ⟨Ψ h, hΨ h⟩))) :=
    fun h => rfl
  have hctr : IsContractingPolydisc B (i'.comp η) Ψ₁ :=
    { const := fun h => by
        show constantCoeff (Ψ₁ h) = g (i (η h))
        rw [hΨ₁, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_killCompl,
          Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply, hT.const, hgη]
      contr := fun h I => by
        show ‖coeff I (Ψ₁ h)‖ ≤ ‖g (i (η h))‖
        rw [hΨ₁, coeff_map, hξ, coeff_killCompl, hgη, hξ]
        exact hT.le _ _
      cst := fun b hb => by
        show Ψ₁ b = C (g (i (η b)))
        have hb' : (⟨Ψ b, hΨ b⟩ : O) = algebraMap P O (η b) :=
          Subtype.ext (by rw [coe_algebraMap_subalgebra]; exact hF.ctr.cst b hb)
        rw [hΨ₁, hb', isTaylorMap_apply_algebraMap p ψ hT, killCompl_C, map_C, hgη, hb'] }
  have hjO : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun a => Ψ (y a)) ∈ O := (hO _).2 (hasBoundedCoeffs_jacobian fun x => hasBoundedCoeffs_of_isContractingPolydisc hF.ctr _)
  let M : Matrix (Fin m) (Fin m) O := Matrix.of fun a b => pderivAddHom hO b ⟨Ψ (y a), hΨ _⟩
  have hj : (⟨Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun a => Ψ (y a)), hjO⟩ : O) = M.det := by
    apply Subtype.ext
    show _ = (O.val : O →+* MvPowerSeries (Fin m) P) M.det
    rw [RingHom.map_det]; rfl
  have hlin1 : (jacobianAtOrigin fun a => Ψ₁ (y a)) = ξ (ψ ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun a => Ψ (y a)), hjO⟩) := by
    rw [hj, ← RingHom.comp_apply, RingHom.map_det]
    unfold jacobianAtOrigin
    congr 1
    ext a b
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, M, RingHom.comp_apply]
    rw [hΨ₁, coeff_map, coeff_killCompl, Finsupp.embDomain_single]
    congr 1
    exact coeff_single_inl_isTaylorMap_eq_pderivAddHom p hO hX ψ z' hT b _
  have hC := (fiberSystemHomogeneous_of_baseChangeAndVolume hV hL L P m B y η Ψ hP hsep hF hSm).1
  have hnorm : ‖jacobianAtOrigin fun a => Ψ₁ (y a)‖ = ‖jacobianAtOrigin fun a => Ψ (y a)‖ := by
    rw [hlin1, hξ, hψ]
    show Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun a => Ψ (y a)) = _
    rw [supNorm_eq_norm_constantCoeff_of_hasConstantNorm hC, constantCoeff_jacobian]
  have hnorm'' : ‖jacobianAtOrigin fun a => Ψ'' (y a)‖ = ‖jacobianAtOrigin fun a => Ψ (y a)‖ := by
    simp only [hΨ'']; rw [jacobianAtOrigin_map]; exact hi' _
  refine ⟨i'.comp η, Ψ₁, fun h => hgη h, fun h I => ?_, ?_⟩
  · rw [hΨ₁, coeff_map, coeff_killCompl, Finsupp.embDomain_eq_mapDomain]; rfl
  · exact ((hV L Q m B y (i'.comp η) Ψ'' hQ hsep hfib''
      (Desingularization.LogResolution.FiberSystems.ResidueFieldCardIsometry.cardLtResidueField_range_comp_of_isometry η i' hi' hSm)).2.2.1 Ψ₁ hctr).2
      (by rw [hnorm, hnorm''])

end Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem

end GenericTaylorFiberSystem

section FiberSystemHomogeneity

universe u

namespace Desingularization.LogResolution.FiberSystems

theorem fiberSystemHomogeneous_of_baseChangeAndVolume {k : Type u} [Field k] {p : ℕ} (hV : FiberSystemBaseChangeAndVolume k p) (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) :
    FiberSystemHomogeneous k :=
  Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem.fiberSystemHomogeneous_of_baseChangeAndVolume hV hL

theorem genericTaylorFiberSystem_of_baseChangeAndVolume {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hV : FiberSystemBaseChangeAndVolume k p)
    (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) : GenericTaylorFiberSystem k p :=
  Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem.genericTaylorFiberSystem_of_baseChangeAndVolume hV hL

end Desingularization.LogResolution.FiberSystems

end FiberSystemHomogeneity
