module

public import Desingularization.LogResolution.IsometricExtensions.NormResidue
public import Mathlib.Algebra.FreeAlgebra.Cardinality
public import Mathlib.RingTheory.Algebraic.Cardinality

@[expose] public section

section ResidueRootLift

open Polynomial

namespace Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

variable {P : Type*} [NormedField P] [IsUltrametricDist P]

lemma norm_sum_le_one {ι : Type*} (s : Finset ι) (t : ι → P) (h : ∀ i, ‖t i‖ ≤ 1) :
    ‖∑ i ∈ s, t i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact norm_add_le_one (h a) ih

lemma residue_sum {ι : Type*} (s : Finset ι) (t : ι → P) (h : ∀ i, ‖t i‖ ≤ 1) :
    residue (∑ i ∈ s, t i) = ∑ i ∈ s, residue (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, residue_add (h a) (norm_sum_le_one s t h), ih]

variable {E₂ : Type*} [NormedField E₂] [IsUltrametricDist E₂]

lemma exists_norm_sub_fstHom_lt_one_of_norm_eval₂_lt_one {A : Subfield P} {G : Subring (P × E₂)} (hG : IsIsometricGraph A G)
    (hroot : ∀ p : G[X], 0 < p.natDegree → ∃ c : G, p.IsRoot c) (u : P) :
    ∀ n, ∀ f : G[X], f.Monic → f.natDegree = n → ‖f.eval₂ (fstHom G) u‖ < 1 →
      ∃ c : G, ‖u - fstHom G c‖ < 1 := by
  intro n
  induction n with
  | zero =>
    intro f hf hn h
    have h1 : f = 1 := by
      have hc := hf.coeff_natDegree
      rw [hn] at hc
      rw [eq_C_of_natDegree_eq_zero hn, hc, C_1]
    rw [h1, eval₂_one, norm_one] at h
    exact absurd h (lt_irrefl _)
  | succ n ih =>
    intro f hf hn h
    obtain ⟨c, hc⟩ := hroot f (by omega)
    set q := f /ₘ (X - C c)
    have e : (X - C c) * q = f := mul_divByMonic_eq_iff_isRoot.2 hc
    have hq : q.Monic := (monic_X_sub_C c).of_mul_monic_left (by rw [e]; exact hf)
    have hdeg := (monic_X_sub_C c).natDegree_mul' hq.ne_zero
    rw [e, natDegree_X_sub_C] at hdeg
    by_cases hc1 : ‖u - fstHom G c‖ < 1
    · exact ⟨c, hc1⟩
    · push Not at hc1
      refine ih q hq (by omega) ?_
      rw [← e, eval₂_mul, norm_mul] at h
      simp only [eval₂_sub, eval₂_X, eval₂_C] at h
      exact lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg _) hc1) h

lemma exists_norm_sub_fstHom_lt_one_of_residue_isRoot {A : Subfield P} {G : Subring (P × E₂)} (hG : IsIsometricGraph A G)
    (hroot : ∀ p : G[X], 0 < p.natDegree → ∃ c : G, p.IsRoot c) (u : P) (hu : ‖u‖ ≤ 1)
    (q : (Desingularization.NonarchimedeanAnalysis.NormResidueField P)[X]) (hq : q.Monic) (hq0 : 0 < q.natDegree) (hqc : ∀ i, ∃ c : G, ‖fstHom G c‖ ≤ 1 ∧ residue (fstHom G c) = q.coeff i)
    (hqu : q.eval (residue u) = 0) : ∃ c : G, ‖u - fstHom G c‖ < 1 := by
  set n := q.natDegree
  choose c hc1 hc2 using fun i : Fin n => hqc i
  let f : G[X] := X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)
  have hdl : (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).degree < (n : WithBot ℕ) :=
    degree_sum_fin_lt _
  have hf : f.Monic := monic_X_pow_add hdl
  have hfn : f.natDegree = n := by
    rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  refine exists_norm_sub_fstHom_lt_one_of_norm_eval₂_lt_one hG hroot u n f hf hfn ?_
  have hev : f.eval₂ (fstHom G) u = u ^ n + ∑ i : Fin n, fstHom G (c i) * u ^ (i : ℕ) := by
    simp [f, eval₂_finset_sum]
  have hpow : ∀ i : ℕ, ‖u ^ i‖ ≤ 1 := fun i => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu
  have hterm : ∀ i : Fin n, ‖fstHom G (c i) * u ^ (i : ℕ)‖ ≤ 1 := fun i =>
    norm_mul_le_one (hc1 i) (hpow i)
  have hun : ‖u ^ n‖ ≤ 1 := hpow n
  have hle : ‖f.eval₂ (fstHom G) u‖ ≤ 1 := by
    rw [hev]; exact norm_add_le_one hun (norm_sum_le_one _ _ hterm)
  rw [← residue_eq_zero_iff hle, hev, residue_add hun (norm_sum_le_one _ _ hterm), residue_pow hu,
    residue_sum _ _ hterm]
  simp only [fun i : Fin n => residue_mul (hc1 i) (hpow (i : ℕ)), residue_pow hu, hc2]
  have := hq.as_sum
  rw [this, eval_add, eval_pow, eval_X, eval_finset_sum] at hqu
  simp only [eval_mul, eval_C, eval_pow, eval_X] at hqu
  rw [← hqu, Fin.sum_univ_eq_sum_range (fun i => q.coeff i * residue u ^ i)]

end Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

end ResidueRootLift

section AlgebraicallyIndependentResidues

open MvPolynomial

namespace Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

variable {P : Type*} [NormedField P] [IsUltrametricDist P]

def normLeOneSubring {K : Type*} [Field K] (φ : K →+* P) : Subring K where
  carrier := {a | ‖φ a‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_mul] at *; exact norm_mul_le_one ha hb
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_add] at *; exact norm_add_le_one ha hb
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

noncomputable def toValuationSubring {K : Type*} [Field K] (φ : K →+* P) :
    normLeOneSubring φ →+* (NormedField.valuation (K := P)).valuationSubring :=
  (φ.comp (normLeOneSubring φ).subtype).codRestrict _ fun a => mem_valuationSubring_iff.2 a.2

lemma norm_eval₂_eq_one_of_coeff_eq_one {K : Type*} [Field K] (φ : K →+* P) {ι : Type*} (t : ι → P)
    (ht : ∀ i, ‖t i‖ ≤ 1) (hind : AlgebraicIndependent (residueFieldOfImage φ) (fun i => residue (t i)))
    (g : MvPolynomial ι (normLeOneSubring φ)) (I : ι →₀ ℕ) (hI : coeff I g = 1) :
    ‖eval₂ (φ.comp (normLeOneSubring φ).subtype) t g‖ = 1 := by
  let O := (NormedField.valuation (K := P)).valuationSubring
  let tO : ι → O := fun i => ⟨t i, mem_valuationSubring_iff.2 (ht i)⟩
  let e : O := eval₂ (toValuationSubring φ) tO g
  have he : (e : P) = eval₂ (φ.comp (normLeOneSubring φ).subtype) t g := by
    have := MvPolynomial.eval₂_comp_left (O.subtype) (toValuationSubring φ) tO g
    exact this
  let ρ : normLeOneSubring φ →+* residueFieldOfImage φ :=
    ((IsLocalRing.residue O).comp (toValuationSubring φ)).codRestrict (residueFieldOfImage φ) fun a =>
      ⟨a, a.2, by rw [residue_def a.2]; rfl⟩
  have hr : IsLocalRing.residue O e ≠ 0 := by
    have h1 := MvPolynomial.eval₂_comp_left (IsLocalRing.residue O) (toValuationSubring φ) tO g
    have h2 : (IsLocalRing.residue O).comp (toValuationSubring φ) = (residueFieldOfImage φ).subtype.comp ρ := by
      ext a; rfl
    have h3 : (IsLocalRing.residue O ∘ tO) = fun i => residue (t i) := by
      funext i; simp only [Function.comp_apply, tO]; rw [residue_def (ht i)]
    change IsLocalRing.residue O (eval₂ (toValuationSubring φ) tO g) ≠ 0
    rw [h1, h2, h3, ← eval₂_map]
    intro h0
    have := hind.eq_zero_of_aeval_eq_zero (map ρ g) h0
    have hc := congrArg (coeff I) this
    rw [coeff_map, hI, map_one, coeff_zero] at hc
    exact one_ne_zero hc
  rw [← he]
  have hle := mem_valuationSubring_iff.1 e.2
  refine le_antisymm hle (not_lt.1 fun hlt => hr ?_)
  exact (residue_valuationSubring_eq_zero_iff e).2 hlt

lemma exists_norm_eval₂_eq_max_norm_coeff {K : Type*} [Field K] (φ : K →+* P) {ι : Type*} (t : ι → P)
    (ht : ∀ i, ‖t i‖ ≤ 1) (hind : AlgebraicIndependent (residueFieldOfImage φ) (fun i => residue (t i)))
    (f : MvPolynomial ι K) (hf : f ≠ 0) :
    ∃ I, ‖eval₂ φ t f‖ = ‖φ (coeff I f)‖ ∧ ∀ J, ‖φ (coeff J f)‖ ≤ ‖φ (coeff I f)‖ := by
  classical
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image f.support (fun J => ‖φ (coeff J f)‖)
    (Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, support_eq_empty]))
  have hmax' : ∀ J, ‖φ (coeff J f)‖ ≤ ‖φ (coeff I f)‖ := fun J => by
    by_cases hJ : J ∈ f.support
    · exact hmax J hJ
    · rw [notMem_support_iff.1 hJ, map_zero, norm_zero]; exact norm_nonneg _
  refine ⟨I, ?_, hmax'⟩
  set c := coeff I f
  have hc : c ≠ 0 := mem_support_iff.1 hI
  have hpos : 0 < ‖φ c‖ := norm_pos_iff.2 ((map_ne_zero φ).2 hc)
  let h := C c⁻¹ * f
  have hb : ∀ J, ‖φ (coeff J h)‖ ≤ 1 := fun J => by
    rw [coeff_C_mul, map_mul, norm_mul, map_inv₀, norm_inv]
    exact inv_mul_le_one_of_le₀ (hmax' J) hpos.le
  let g : MvPolynomial ι (normLeOneSubring φ) := ∑ J ∈ h.support, monomial J (⟨coeff J h, hb J⟩ : normLeOneSubring φ)
  have hmap : map (normLeOneSubring φ).subtype g = h := by
    simp only [g, map_sum, map_monomial]
    conv_rhs => rw [h.as_sum]
    rfl
  have hgI : coeff I g = 1 := Subtype.ext (by
    have := congrArg (coeff I) hmap
    rw [coeff_map] at this
    change ((coeff I g : normLeOneSubring φ) : K) = 1
    rw [← Subring.coe_subtype, this]
    simp only [h, coeff_C_mul]
    exact inv_mul_cancel₀ hc)
  have h1 := norm_eval₂_eq_one_of_coeff_eq_one φ t ht hind g I hgI
  rw [← eval₂_map, hmap] at h1
  have h2 : eval₂ φ t h = φ c⁻¹ * eval₂ φ t f := by
    simp only [h, eval₂_mul, eval₂_C]
  rw [h2, norm_mul, map_inv₀, norm_inv] at h1
  field_simp at h1
  linarith

lemma norm_eval₂_eq_of_algebraicIndependent_residue {K : Type*} [Field K] (φ₁ φ₂ : K →+* P) (h : ∀ a, ‖φ₁ a‖ = ‖φ₂ a‖) {ι : Type*}
    (t₁ t₂ : ι → P) (ht₁ : ∀ i, ‖t₁ i‖ ≤ 1) (ht₂ : ∀ i, ‖t₂ i‖ ≤ 1)
    (h₁ : AlgebraicIndependent (residueFieldOfImage φ₁) (fun i => residue (t₁ i)))
    (h₂ : AlgebraicIndependent (residueFieldOfImage φ₂) (fun i => residue (t₂ i))) (f : MvPolynomial ι K) :
    ‖eval₂ φ₁ t₁ f‖ = ‖eval₂ φ₂ t₂ f‖ := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨I₁, e₁, m₁⟩ := exists_norm_eval₂_eq_max_norm_coeff φ₁ t₁ ht₁ h₁ f hf
  obtain ⟨I₂, e₂, m₂⟩ := exists_norm_eval₂_eq_max_norm_coeff φ₂ t₂ ht₂ h₂ f hf
  rw [e₁, e₂]
  refine le_antisymm ?_ ?_
  · rw [h]; exact m₂ I₁
  · rw [← h]; exact m₁ I₂

end Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

end AlgebraicallyIndependentResidues

section GraphSwap

open Polynomial

namespace Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

variable {E₁ E₂ : Type*} [NormedField E₁] [NormedField E₂] [IsUltrametricDist E₁]
  [IsUltrametricDist E₂]

def swap (G : Subring (E₁ × E₂)) : Subring (E₂ × E₁) :=
  G.map (RingEquiv.prodComm : E₁ × E₂ ≃+* E₂ × E₁).toRingHom

lemma mem_swap {G : Subring (E₁ × E₂)} {z : E₂ × E₁} : z ∈ swap G ↔ z.swap ∈ G := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro h
    exact ⟨z.swap, h, by simp⟩

lemma maximal_swap {G : Subring (E₁ × E₂)} (hG : Maximal (IsIsometricGraph (⊤ : Subfield E₁)) G) :
    Maximal (IsIsometricGraph (⊤ : Subfield E₂)) (swap G) := by
  have gd : ∀ {H : Subring (E₁ × E₂)}, IsIsometricGraph (⊤ : Subfield E₁) H → IsIsometricGraph (⊤ : Subfield E₂) (swap H) :=
    fun {H} hH z hz => ⟨((hH _ (mem_swap.1 hz)).1).symm, trivial⟩
  have gd' : ∀ {H : Subring (E₂ × E₁)}, IsIsometricGraph (⊤ : Subfield E₂) H → IsIsometricGraph (⊤ : Subfield E₁) (swap H) :=
    fun {H} hH z hz => ⟨((hH _ (mem_swap.1 hz)).1).symm, trivial⟩
  refine ⟨gd hG.prop, fun H hH hle z hz => ?_⟩
  have h1 : G ≤ swap H := fun w hw => mem_swap.2 (hle (mem_swap.2 (by simpa using hw)))
  have h2 := hG.le_of_ge (gd' hH) h1
  exact mem_swap.2 (h2 (mem_swap.2 (by simpa using hz)))

variable {P Q : Type*} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]

lemma surjective_fstHom_of_isMaximalValuedField (hP : IsMaximalValuedField P) (hQ : IsMaximalValuedField Q) {G : Subring (P × Q)}
    (hG : Maximal (IsIsometricGraph (⊤ : Subfield P)) G) {K₁ : Type*} [CommRing K₁] [Algebra K₁ (Desingularization.NonarchimedeanAnalysis.NormResidueField P)]
    [Algebra.IsAlgebraic K₁ (Desingularization.NonarchimedeanAnalysis.NormResidueField P)] (hinj : Function.Injective (algebraMap K₁ (Desingularization.NonarchimedeanAnalysis.NormResidueField P)))
    (hK : ∀ r : K₁, ∃ c : G, ‖fstHom G c‖ ≤ 1 ∧ residue (fstHom G c) = algebraMap K₁ (Desingularization.NonarchimedeanAnalysis.NormResidueField P) r) :
    Function.Surjective (fstHom G) := by
  letI : Field G := (isField_of_maximal hG).toField
  haveI := hP.ac
  haveI := hQ.ac
  haveI : CompleteSpace P := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete hP.sph
  haveI : CompleteSpace Q := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete hQ.sph
  have hroot := exists_isRoot_of_maximal (A := ⊤) (by simp) (fun x _ _ _ _ => trivial) hG
  intro b
  refine exists_fstHom_eq_of_maximal hG hQ.sph hroot (fun b _ _ => hQ.onto ‖b‖ (norm_nonneg _)) ?_ b trivial
  intro u _ hu
  obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K₁) (residue u)
  set q := p.map (algebraMap K₁ (Desingularization.NonarchimedeanAnalysis.NormResidueField P))
  have hq0 : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hp0
  set q' := q * C q.leadingCoeff⁻¹
  have hq' : q'.Monic := monic_mul_leadingCoeff_inv hq0
  have hqu : q'.eval (residue u) = 0 := by
    rw [eval_mul, eval_map, ← aeval_def, hp, zero_mul]
  have hdeg : 0 < q'.natDegree := by
    rcases Nat.eq_zero_or_pos q'.natDegree with h | h
    · exfalso
      have h1 : q' = 1 := by
        have hc := hq'.coeff_natDegree
        rw [h] at hc
        rw [eq_C_of_natDegree_eq_zero h, hc, C_1]
      rw [h1, eval_one] at hqu
      exact one_ne_zero hqu
    · exact h
  have hmem : ∀ r : K₁, algebraMap K₁ (Desingularization.NonarchimedeanAnalysis.NormResidueField P) r ∈ residueFieldOfImage (fstHom G) := fun r => by
    obtain ⟨c, h1, h2⟩ := hK r
    exact ⟨c, h1, h2⟩
  have hqc : ∀ i, q'.coeff i ∈ residueFieldOfImage (fstHom G) := fun i => by
    rw [coeff_mul_C]
    refine Subfield.mul_mem _ ?_ (Subfield.inv_mem _ ?_)
    · rw [coeff_map]; exact hmem _
    · rw [leadingCoeff, coeff_map]; exact hmem _
  exact exists_norm_sub_fstHom_lt_one_of_residue_isRoot hG.prop hroot u hu.le q' hq' hdeg (fun i => hqc i) hqu

end Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

end GraphSwap

open Cardinal

namespace Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma card_residueFieldOfImage_le {K : Type u} [Field K] (φ : K →+* P) : #(residueFieldOfImage φ) ≤ #K := by
  have h : (residueFieldOfImage φ : Set (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) ⊆ Set.range (fun c : K => residue (φ c)) := by
    rintro _ ⟨c, _, rfl⟩; exact ⟨c, rfl⟩
  exact (Cardinal.mk_le_mk_of_subset h).trans Cardinal.mk_range_le

lemma card_transcendenceBasis_eq (F : Subfield (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (hF : #F < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (h0 : ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P))
    (T : Set (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (hT : IsTranscendenceBasis F (Subtype.val : T → Desingularization.NonarchimedeanAnalysis.NormResidueField P)) :
    #T = #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
  refine le_antisymm (Cardinal.mk_set_le T) (not_lt.1 fun h => ?_)
  haveI := hT.isAlgebraic
  have h1 := Algebra.IsAlgebraic.cardinalMk_le_max
    (Algebra.adjoin F (Set.range (Subtype.val : T → Desingularization.NonarchimedeanAnalysis.NormResidueField P))) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)
  have h2 := Algebra.cardinalMk_adjoin_le (R := F) (Set.range (Subtype.val : T → Desingularization.NonarchimedeanAnalysis.NormResidueField P))
  have hT2 : #(Set.range (Subtype.val : T → Desingularization.NonarchimedeanAnalysis.NormResidueField P)) = #T := by rw [Subtype.range_coe]
  have h3 : #F ⊔ #(Set.range (Subtype.val : T → Desingularization.NonarchimedeanAnalysis.NormResidueField P)) ⊔ ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
    max_lt (max_lt hF (hT2 ▸ h)) h0
  exact lt_irrefl _ (h1.trans_lt (max_lt (h2.trans_lt h3) h0))

lemma isTranscendenceBasis_congr {L : Type*} [Field L] {F₁ F₂ : Subfield L} (h : F₁ = F₂) {T : Set L}
    (hT : IsTranscendenceBasis F₁ (Subtype.val : T → L)) :
    IsTranscendenceBasis F₂ (Subtype.val : T → L) := by
  subst h; exact hT

lemma exists_transcendenceBasis_equiv (M : Subfield P) (σ : M →+* P)
    (hcase : (ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∧ #M < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) ∨ Set.range σ = (M : Set P)) :
    ∃ T T' : Set (Desingularization.NonarchimedeanAnalysis.NormResidueField P), IsTranscendenceBasis (residueFieldOfImage M.subtype) (Subtype.val : T → Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∧
      IsTranscendenceBasis (residueFieldOfImage σ) (Subtype.val : T' → Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∧ Nonempty (T ≃ T') := by
  obtain ⟨T, hT⟩ := exists_isTranscendenceBasis (residueFieldOfImage M.subtype) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)
  rcases hcase with ⟨h0, hM⟩ | h
  · obtain ⟨T', hT'⟩ := exists_isTranscendenceBasis (residueFieldOfImage σ) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)
    refine ⟨T, T', hT, hT', Cardinal.eq.1 ?_⟩
    rw [card_transcendenceBasis_eq _ ((card_residueFieldOfImage_le _).trans_lt hM) h0 T hT,
      card_transcendenceBasis_eq _ ((card_residueFieldOfImage_le _).trans_lt hM) h0 T' hT']
  · have hK : residueFieldOfImage M.subtype = residueFieldOfImage σ := by
      ext r
      constructor
      · rintro ⟨m, h1, h2⟩
        have : (m : P) ∈ Set.range σ := by rw [h]; exact m.2
        obtain ⟨c, hc⟩ := this
        exact ⟨c, by rw [hc]; exact h1, by rw [hc]; exact h2⟩
      · rintro ⟨c, h1, h2⟩
        have : σ c ∈ (M : Set P) := by rw [← h]; exact ⟨c, rfl⟩
        exact ⟨⟨σ c, this⟩, h1, h2⟩
    exact ⟨T, T, hT, isTranscendenceBasis_congr hK hT, ⟨Equiv.refl _⟩⟩

end Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph
