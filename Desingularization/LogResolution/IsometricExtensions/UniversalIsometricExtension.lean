module

public import Desingularization.LogResolution.IsometricExtensions.NormResidue
public import Mathlib.Algebra.FreeAlgebra.Cardinality
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Desingularization.CompleteValuedFields.AmalgamationDefs
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

section TranscendenceBasisCardinality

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
    simp [f, eval₂_finsetSum]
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
  rw [this, eval_add, eval_pow, eval_X, eval_finsetSum] at hqu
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
    (g : MvPolynomial ι (normLeOneSubring φ)) (I : ι →₀ ℕ) (hI : AddMonoidAlgebra.coeff g I = 1) :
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
    have hc := congrArg (AddMonoidAlgebra.coeff · I) this
    rw [coeff_map, hI, map_one, MvPolynomial.coeff_zero, Finsupp.zero_apply] at hc
    exact one_ne_zero hc
  rw [← he]
  have hle := mem_valuationSubring_iff.1 e.2
  refine le_antisymm hle (not_lt.1 fun hlt => hr ?_)
  exact (residue_valuationSubring_eq_zero_iff e).2 hlt

lemma exists_norm_eval₂_eq_max_norm_coeff {K : Type*} [Field K] (φ : K →+* P) {ι : Type*} (t : ι → P)
    (ht : ∀ i, ‖t i‖ ≤ 1) (hind : AlgebraicIndependent (residueFieldOfImage φ) (fun i => residue (t i)))
    (f : MvPolynomial ι K) (hf : f ≠ 0) :
    ∃ I, ‖eval₂ φ t f‖ = ‖φ (AddMonoidAlgebra.coeff f I)‖ ∧ ∀ J, ‖φ (AddMonoidAlgebra.coeff f J)‖ ≤ ‖φ (AddMonoidAlgebra.coeff f I)‖ := by
  classical
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image f.support (fun J => ‖φ (AddMonoidAlgebra.coeff f J)‖)
    (Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, support_eq_empty]))
  have hmax' : ∀ J, ‖φ (AddMonoidAlgebra.coeff f J)‖ ≤ ‖φ (AddMonoidAlgebra.coeff f I)‖ := fun J => by
    by_cases hJ : J ∈ f.support
    · exact hmax J hJ
    · rw [notMem_support_iff.1 hJ, map_zero, norm_zero]; exact norm_nonneg _
  refine ⟨I, ?_, hmax'⟩
  set c := AddMonoidAlgebra.coeff f I
  have hc : c ≠ 0 := mem_support_iff.1 hI
  have hpos : 0 < ‖φ c‖ := norm_pos_iff.2 ((map_ne_zero φ).2 hc)
  let h := C c⁻¹ * f
  have hb : ∀ J, ‖φ (AddMonoidAlgebra.coeff h J)‖ ≤ 1 := fun J => by
    rw [coeff_C_mul, map_mul, norm_mul, map_inv₀, norm_inv]
    exact inv_mul_le_one_of_le₀ (hmax' J) hpos.le
  let g : MvPolynomial ι (normLeOneSubring φ) := ∑ J ∈ h.support, monomial J (⟨AddMonoidAlgebra.coeff h J, hb J⟩ : normLeOneSubring φ)
  have hmap : map (normLeOneSubring φ).subtype g = h := by
    simp only [g, map_sum, map_monomial]
    conv_rhs => rw [h.as_sum]
    rfl
  have hgI : AddMonoidAlgebra.coeff g I = 1 := Subtype.ext (by
    have := congrArg (AddMonoidAlgebra.coeff · I) hmap
    rw [coeff_map] at this
    change ((AddMonoidAlgebra.coeff g I : normLeOneSubring φ) : K) = 1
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

end TranscendenceBasisCardinality

section RelativelyAlgClosedClosure

section IsometryExtension

open Cardinal

namespace Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u

theorem isometryExtends : IsometryExtends.{u} := by
  intro P _ _ hP M σ hσ hcase
  obtain ⟨T, T', hT, hT', ⟨e⟩⟩ := exists_transcendenceBasis_equiv M σ hcase
  choose t ht1 ht2 using fun r : T => exists_residue_eq (r : Desingularization.NonarchimedeanAnalysis.NormResidueField P)
  choose t' ht1' ht2' using fun r : T' => exists_residue_eq (r : Desingularization.NonarchimedeanAnalysis.NormResidueField P)
  let τ : T → P := fun r => t' (e r)
  have hind₁ : AlgebraicIndependent (residueFieldOfImage M.subtype) (fun r => residue (t r)) := by
    have : (fun r : T => residue (t r)) = Subtype.val := funext ht2
    rw [this]; exact hT.1
  have hind₂ : AlgebraicIndependent (residueFieldOfImage σ) (fun r => residue (τ r)) := by
    have : (fun r : T => residue (τ r)) = (Subtype.val : T' → Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∘ e :=
      funext fun r => ht2' (e r)
    rw [this]; exact hT'.1.comp e e.injective
  let Φ : MvPolynomial T M →+* P × P :=
    (MvPolynomial.eval₂Hom M.subtype t).prod (MvPolynomial.eval₂Hom σ τ)
  have hG₀ : IsIsometricGraph (⊤ : Subfield P) Φ.range := by
    rintro _ ⟨f, rfl⟩
    exact ⟨norm_eval₂_eq_of_algebraicIndependent_residue M.subtype σ (fun a => (hσ a).symm) t τ ht1 (fun r => ht1' (e r)) hind₁
      hind₂ f, trivial⟩
  obtain ⟨G, hle, hG⟩ := exists_ge_maximal ⊤ Φ.range hG₀
  have memΦ : ∀ f, Φ f ∈ G := fun f => hle ⟨f, rfl⟩
  have eΦ : ∀ f, Φ f = (MvPolynomial.eval₂ M.subtype t f, MvPolynomial.eval₂ σ τ f) :=
    fun f => rfl
  have h1 : Function.Surjective (fstHom G) := by
    haveI := hT.isAlgebraic
    refine surjective_fstHom_of_isMaximalValuedField hP hP hG (K₁ := Algebra.adjoin (residueFieldOfImage M.subtype)
      (Set.range (Subtype.val : T → Desingularization.NonarchimedeanAnalysis.NormResidueField P))) Subtype.val_injective ?_
    letI : Field G := (isField_of_maximal hG).toField
    have hsub : (Algebra.adjoin (residueFieldOfImage M.subtype) (Set.range (Subtype.val : T → Desingularization.NonarchimedeanAnalysis.NormResidueField P))).toSubring ≤
        (residueFieldOfImage (fstHom G)).toSubring := by
      rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
      rintro _ (⟨⟨r, c, hc1, hc2⟩, rfl⟩ | ⟨r, rfl⟩)
      · refine ⟨⟨_, memΦ (MvPolynomial.C c)⟩, ?_, ?_⟩
        · simpa [fstHom, eΦ] using hc1
        · convert hc2 using 1 <;> first | rfl | simp [fstHom, eΦ]
      · refine ⟨⟨_, memΦ (MvPolynomial.X r)⟩, ?_, ?_⟩
        · simpa [fstHom, eΦ] using ht1 r
        · simpa [fstHom, eΦ] using ht2 r
    intro r
    exact hsub r.2
  have h2 : Function.Surjective (sndHom G) := by
    haveI := hT'.isAlgebraic
    have memS : ∀ f, (Φ f).swap ∈ swap G := fun f => mem_swap.2 (by simpa using memΦ f)
    have h2' : Function.Surjective (fstHom (swap G)) := by
      refine surjective_fstHom_of_isMaximalValuedField hP hP (maximal_swap hG) (K₁ := Algebra.adjoin (residueFieldOfImage σ)
        (Set.range (Subtype.val : T' → Desingularization.NonarchimedeanAnalysis.NormResidueField P))) Subtype.val_injective ?_
      letI : Field (swap G) := (isField_of_maximal (maximal_swap hG)).toField
      have hsub : (Algebra.adjoin (residueFieldOfImage σ) (Set.range (Subtype.val : T' → Desingularization.NonarchimedeanAnalysis.NormResidueField P))).toSubring ≤
          (residueFieldOfImage (fstHom (swap G))).toSubring := by
        rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
        rintro _ (⟨⟨r, c, hc1, hc2⟩, rfl⟩ | ⟨r, rfl⟩)
        · refine ⟨⟨_, memS (MvPolynomial.C c)⟩, ?_, ?_⟩
          · simpa [fstHom, eΦ] using hc1
          · convert hc2 using 1 <;> first | rfl | simp [fstHom, eΦ]
        · refine ⟨⟨_, memS (MvPolynomial.X (e.symm r))⟩, ?_, ?_⟩
          · simpa [fstHom, eΦ, τ] using ht1' r
          · simpa [fstHom, eΦ, τ] using ht2' r
      intro r
      exact hsub r.2
    intro b
    obtain ⟨⟨z, hz⟩, hzb⟩ := h2' b
    exact ⟨⟨z.swap, mem_swap.1 hz⟩, hzb⟩
  let e₁ := RingEquiv.ofBijective (fstHom G) ⟨fstHom_injective hG.prop, h1⟩
  let e₂ := RingEquiv.ofBijective (sndHom G) ⟨sndHom_injective hG.prop, h2⟩
  have key : ∀ z, (e₁.symm.trans e₂) (fstHom G z) = sndHom G z := fun z => by
    change e₂ (e₁.symm (e₁ z)) = _
    rw [e₁.symm_apply_apply]; rfl
  refine ⟨e₁.symm.trans e₂, fun x => ?_, fun x => ?_⟩
  · obtain ⟨z, rfl⟩ := h1 x
    rw [key]; exact (norm_fstHom_eq_norm_sndHom hG.prop z).symm
  · have hm : ((x : P), σ x) ∈ G := by simpa [eΦ] using memΦ (MvPolynomial.C x)
    exact key ⟨_, hm⟩

end Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

end IsometryExtension

section RelativelyAlgClosedClosure

open Polynomial

namespace Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

variable {S : Type*} [NormedField S] [IsUltrametricDist S]

lemma exists_norm_sub_lt_of_norm_eval₂_lt_pow {K : Type*} [Field K] (φ : K →+* S)
    (hroot : ∀ p : K[X], 0 < p.natDegree → ∃ c : K, p.IsRoot c) (x : S) {ε : ℝ} (hε : 0 < ε) :
    ∀ n, ∀ f : K[X], f.Monic → f.natDegree = n → ‖f.eval₂ φ x‖ < ε ^ n →
      ∃ c : K, ‖x - φ c‖ < ε := by
  intro n
  induction n with
  | zero =>
    intro f hf hn h
    have h1 : f = 1 := by
      have hc := hf.coeff_natDegree
      rw [hn] at hc
      rw [eq_C_of_natDegree_eq_zero hn, hc, C_1]
    rw [h1, eval₂_one, norm_one, pow_zero] at h
    exact absurd h (lt_irrefl _)
  | succ n ih =>
    intro f hf hn h
    obtain ⟨c, hc⟩ := hroot f (by omega)
    set q := f /ₘ (X - C c)
    have e : (X - C c) * q = f := mul_divByMonic_eq_iff_isRoot.2 hc
    have hq : q.Monic := (monic_X_sub_C c).of_mul_monic_left (by rw [e]; exact hf)
    have hdeg := (monic_X_sub_C c).natDegree_mul' hq.ne_zero
    rw [e, natDegree_X_sub_C] at hdeg
    by_cases hc1 : ‖x - φ c‖ < ε
    · exact ⟨c, hc1⟩
    · push Not at hc1
      refine ih q hq (by omega) ?_
      rw [← e, eval₂_mul, norm_mul] at h
      simp only [eval₂_sub, eval₂_X, eval₂_C] at h
      rw [pow_succ] at h
      by_contra hh
      push Not at hh
      have := mul_le_mul hc1 hh (pow_nonneg hε.le n) (norm_nonneg _)
      rw [mul_comm] at this
      linarith

lemma isRelativelyAlgClosed_closure [IsAlgClosed S] (F B : Subfield S) (hF : ∀ p : F[X], 0 < p.natDegree → ∃ c, p.IsRoot c)
    (hB : (B : Set S) = closure (F : Set S)) : IsRelativelyAlgClosed B := by
  intro x q hq0 hqB hqx
  set q₁ := q * C q.leadingCoeff⁻¹
  have hq₁ : q₁.Monic := monic_mul_leadingCoeff_inv hq0
  have hq₁x : q₁.eval x = 0 := by rw [eval_mul, hqx, zero_mul]
  have hq₁B : ∀ i, q₁.coeff i ∈ B := fun i => by
    rw [coeff_mul_C]; exact Subfield.mul_mem _ (hqB i) (Subfield.inv_mem _ (hqB _))
  set n := q₁.natDegree
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      have h1 : q₁ = 1 := by
        have h' : q₁.natDegree = 0 := h
        have hc := hq₁.coeff_natDegree
        rw [h'] at hc
        rw [eq_C_of_natDegree_eq_zero h', hc, C_1]
      rw [h1, eval_one] at hq₁x
      exact one_ne_zero hq₁x
    · exact h
  have hxB : x ∈ closure (F : Set S) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set R := max 1 ‖x‖
    have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
    set δ := ε ^ n / R ^ n
    have hδ : 0 < δ := div_pos (pow_pos hε n) (pow_pos hR n)
    have happ : ∀ i : Fin n, ∃ a ∈ (F : Set S), ‖q₁.coeff i - a‖ < δ := fun i => by
      have : q₁.coeff i ∈ closure (F : Set S) := by rw [← hB]; exact hq₁B i
      obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.1 this δ hδ
      exact ⟨a, ha, by rwa [dist_eq_norm] at hd⟩
    choose a ha had using happ
    let f : F[X] := X ^ n + ∑ i : Fin n, C (⟨a i, ha i⟩ : F) * X ^ (i : ℕ)
    have hdl : (∑ i : Fin n, C (⟨a i, ha i⟩ : F) * X ^ (i : ℕ)).degree < (n : WithBot ℕ) :=
      degree_sum_fin_lt _
    have hf : f.Monic := monic_X_pow_add hdl
    have hfn : f.natDegree = n := by
      rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
    have hev : f.eval₂ F.subtype x = x ^ n + ∑ i : Fin n, a i * x ^ (i : ℕ) := by
      simp [f, eval₂_finsetSum]
    have hq₁e : q₁.eval x = x ^ n + ∑ i : Fin n, q₁.coeff i * x ^ (i : ℕ) := by
      conv_lhs => rw [hq₁.as_sum]
      rw [eval_add, eval_pow, eval_X, eval_finsetSum, ← Fin.sum_univ_eq_sum_range
        (fun i => eval x (C (q₁.coeff i) * X ^ i))]
      simp
      rfl
    have hsmall : ‖f.eval₂ F.subtype x‖ < ε ^ n := by
      have : f.eval₂ F.subtype x = ∑ i : Fin n, (a i - q₁.coeff i) * x ^ (i : ℕ) := by
        rw [hev, Finset.sum_congr rfl (fun i _ => sub_mul (a i) (q₁.coeff i) (x ^ (i : ℕ))),
          Finset.sum_sub_distrib]
        have := hq₁e
        rw [hq₁x] at this
        linear_combination (-1 : S) * this
      rw [this]
      refine Desingularization.AbsorbingWords.SphericallyCompleteRoots.norm_sum_lt _ _ (pow_pos hε n) fun i _ => ?_
      rw [norm_mul, norm_pow, norm_sub_rev]
      have hxi : ‖x‖ ^ (i : ℕ) ≤ R ^ n :=
        (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
          (pow_le_pow_right₀ (le_max_left _ _) i.2.le)
      calc ‖q₁.coeff i - a i‖ * ‖x‖ ^ (i : ℕ) ≤ ‖q₁.coeff i - a i‖ * R ^ n :=
            mul_le_mul_of_nonneg_left hxi (norm_nonneg _)
        _ < δ * R ^ n := mul_lt_mul_of_pos_right (had i) (pow_pos hR n)
        _ = ε ^ n := div_mul_cancel₀ _ (pow_pos hR n).ne'
    obtain ⟨c, hc⟩ := exists_norm_sub_lt_of_norm_eval₂_lt_pow F.subtype hF x hε n f hf hfn hsmall
    exact ⟨c, c.2, by rwa [dist_eq_norm]⟩
  rw [← hB] at hxB
  exact hxB

end Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

end RelativelyAlgClosedClosure

end RelativelyAlgClosedClosure

section SmallExtensionEmbedding

open Cardinal Polynomial

namespace Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u

lemma exists_norm_eq_one_forall_one_le_norm_sub_sndHom {S P : Type u} [NormedField S] [IsUltrametricDist S] [NormedField P]
    [IsUltrametricDist P] {A : Subfield S} {G : Subring (S × P)} (hG : IsIsometricGraph A G) (F : Subfield S)
    (hB : ∀ c : G, fstHom G c ∈ closure (F : Set S)) (hcard : #F < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) :
    ∃ y : P, ‖y‖ = 1 ∧ ∀ c : G, 1 ≤ ‖y - sndHom G c‖ := by
  classical
  let Z : Set (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := {r | ∃ c : G, ‖sndHom G c‖ ≤ 1 ∧ residue (sndHom G c) = r}
  have hZ : #Z ≤ #F := by
    choose c hc1 hc2 using fun r : Z => r.2
    have : ∀ r : Z, ∃ a : F, ‖fstHom G (c r) - a‖ < 1 := fun r => by
      obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.1 (hB (c r)) 1 one_pos
      exact ⟨⟨a, ha⟩, by rwa [dist_eq_norm] at hd⟩
    choose a ha using this
    refine Cardinal.mk_le_of_injective (f := a) fun r r' hrr => ?_
    have h1 : ‖fstHom G (c r) - fstHom G (c r')‖ < 1 := by
      have : fstHom G (c r) - fstHom G (c r') = (fstHom G (c r) - a r) + -(fstHom G (c r') - a r') := by
        rw [hrr]; ring
      rw [this]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt (ha r) (by rw [norm_neg]; exact ha r'))
    rw [norm_fstHom_sub_eq_norm_sndHom_sub hG] at h1
    apply Subtype.ext
    rw [← hc2 r, ← hc2 r']
    exact (residue_eq_residue_iff (hc1 r) (hc1 r')).2 h1
  have : ∃ r : Desingularization.NonarchimedeanAnalysis.NormResidueField P, r ∉ Z := by
    by_contra h
    push Not at h
    have : #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) ≤ #Z := by
      rw [← Cardinal.mk_univ]; exact Cardinal.mk_le_mk_of_subset fun r _ => h r
    exact absurd (this.trans hZ) (not_le.2 hcard)
  obtain ⟨r, hr⟩ := this
  obtain ⟨y, hy1, hy2⟩ := exists_residue_eq r
  have hr0 : r ≠ 0 := fun h => hr ⟨0, by simp, by rw [h, map_zero, residue_zero]⟩
  refine ⟨y, norm_eq_one_of_residue_ne_zero hy1 (hy2 ▸ hr0), fun c => not_lt.1 fun hlt => hr ?_⟩
  have hc1 : ‖sndHom G c‖ ≤ 1 := by
    have : sndHom G c = y + -(y - sndHom G c) := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy1 (by rw [norm_neg]; exact hlt.le))
  exact ⟨c, hc1, by rw [← hy2]; exact (residue_eq_residue_iff hc1 hy1).2 (by rw [norm_sub_rev]; exact hlt)⟩

theorem smallExtensionEmbeds (hA : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) : SmallExtensionEmbeds.{u} := by
  intro P _ _ hP M E _ _ _ i j hi hj h0 hE
  obtain ⟨S, _, _, _, _, s, hs⟩ := hA E
  haveI := hP.ac
  haveI : CompleteSpace P := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete hP.sph
  let F₀ : Subfield S := s.fieldRange
  let Ea : IntermediateField F₀ S := algebraicClosure F₀ S
  haveI : IsAlgClosed Ea := IsAlgClosure.isAlgClosed F₀
  let F : Subfield S := Ea.toSubfield
  let B : Subfield S := F.topologicalClosure
  have hBc : (B : Set S) = closure (F : Set S) := rfl
  have hF : ∀ p : F[X], 0 < p.natDegree → ∃ c, p.IsRoot c := fun p hp =>
    IsAlgClosed.exists_root (k := Ea) p (by
      rw [degree_eq_natDegree (ne_zero_of_natDegree_gt hp)]; exact_mod_cast hp.ne')
  have hBrel : IsRelativelyAlgClosed B := isRelativelyAlgClosed_closure F B hF hBc
  have hBcl : IsClosed (B : Set S) := Subfield.isClosed_topologicalClosure F
  have hsB : ∀ x, s x ∈ B := fun x =>
    Subfield.le_topologicalClosure F (show s x ∈ Ea from
      IntermediateField.algebraMap_mem Ea (⟨s x, x, rfl⟩ : F₀))
  have hcard : #F < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
    haveI : Algebra.IsAlgebraic F₀ Ea := algebraicClosure.isAlgebraic F₀ S
    have h1 : #Ea ≤ max #F₀ ℵ₀ := Algebra.IsAlgebraic.cardinalMk_le_max F₀ Ea
    have h2 : #F₀ ≤ #E := Cardinal.mk_range_le
    exact lt_of_le_of_lt h1 (max_lt (h2.trans_lt hE) h0)
  let Φ : M →+* S × P := (s.comp j).prod i
  have hG₀ : IsIsometricGraph B Φ.range := by
    rintro _ ⟨x, rfl⟩
    refine ⟨?_, hsB _⟩
    change ‖s (j x)‖ = ‖i x‖
    rw [hs, hj, hi]
  obtain ⟨G, hle, hG⟩ := exists_ge_maximal B Φ.range hG₀
  have hroot := exists_isRoot_of_maximal hBcl hBrel hG
  have hsurj : ∀ b ∈ B, ∃ c : G, fstHom G c = b := by
    refine exists_fstHom_eq_of_maximal hG hP.sph hroot (fun b _ _ => hP.onto ‖b‖ (norm_nonneg _)) ?_
    intro u huB hu
    by_contra hne
    push Not at hne
    obtain ⟨y, hy, hy'⟩ := exists_norm_eq_one_forall_one_le_norm_sub_sndHom hG.prop F (fun c => by rw [← hBc]; exact (hG.prop _ c.2).2)
      hcard
    exact false_of_maximal_of_one_le_norm_sub hG hroot u huB hu hne y hy hy'
  choose κ hκ using fun x : E => hsurj _ (hsB x)
  have inj := fstHom_injective hG.prop
  let ι : E →+* P :=
    { toFun := fun x => sndHom G (κ x)
      map_one' := by
        have : κ 1 = 1 := inj (by rw [hκ, map_one, map_one])
        rw [this, map_one]
      map_mul' := fun x y => by
        have : κ (x * y) = κ x * κ y := inj (by rw [hκ, map_mul, map_mul, hκ, hκ])
        rw [this, map_mul]
      map_zero' := by
        have : κ 0 = 0 := inj (by rw [hκ, map_zero, map_zero])
        rw [this, map_zero]
      map_add' := fun x y => by
        have : κ (x + y) = κ x + κ y := inj (by rw [hκ, map_add, map_add, hκ, hκ])
        rw [this, map_add] }
  refine ⟨ι, fun x => ?_, fun x => ?_⟩
  · change ‖sndHom G (κ x)‖ = ‖x‖
    rw [← norm_fstHom_eq_norm_sndHom hG.prop, hκ, hs]
  · have hm : Φ x ∈ G := hle ⟨x, rfl⟩
    have : κ (j x) = ⟨Φ x, hm⟩ := inj (by rw [hκ]; rfl)
    change sndHom G (κ (j x)) = i x
    rw [this]; rfl

end Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

end SmallExtensionEmbedding

section UniversalIsometricExtension

namespace Desingularization.LogResolution.FiberSystems

universe u

theorem isometryExtends : IsometryExtends.{u} := Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph.isometryExtends

theorem smallExtensionEmbeds_of_existsIsometricCompleteAlgClosed (hA : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) : SmallExtensionEmbeds.{u} :=
  MaximalIsometricGraph.smallExtensionEmbeds hA

end Desingularization.LogResolution.FiberSystems

end UniversalIsometricExtension
