module

public import Desingularization.LogResolution.HahnFieldEmbeddings.PolynomialNormEstimates

@[expose] public section

section GroundClassLetters

open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.LetterComposition
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [IsUltrametricDist F] [Algebra k F]

def PreservesGroundClass {e : ℕ} (ℓ : ParametrizedPointMap k v F e) : Prop :=
  ∀ P s, IsIsometricPoint v P → (∀ i, ‖s i‖ ≤ 1) → Desingularization.AbsorbingWords.SameGraded P (ℓ.act P s)

theorem norm_restrictPoint_le_one {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) (r : v.integer) : ‖restrictPoint P v.integer r‖ ≤ 1 := by
  have : ‖P (r : K)‖₊ ≤ 1 := (hP r).trans_le r.2
  exact this

theorem isAdmissible_evalPoint_restrictPoint {e : ℕ} {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {s : Fin e → F} (hs : ∀ i, ‖s i‖ ≤ 1) :
    Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) :=
  Desingularization.HenselianFunctions.Overconvergence.isAdmissible_evalPoint v v.integer le_rfl (restrictPoint P v.integer) (fun r => hP r) s hs

theorem isIsometricPoint_of_norm_eq {P Q : K →ₐ[k] F} (hP : IsIsometricPoint v P) (h : ∀ f, ‖Q f‖ = ‖P f‖) : IsIsometricPoint v Q :=
  fun f => by rw [← hP f]; exact NNReal.eq (by simpa using h f)

theorem isIsometricPoint_of_sameGraded {P Q : K →ₐ[k] F} (hP : IsIsometricPoint v P) (h : Desingularization.AbsorbingWords.SameGraded P Q) : IsIsometricPoint v Q :=
  isIsometricPoint_of_norm_eq hP h.norm_eq

theorem rename_mem_maximalIdealMvPolynomial {a n : ℕ} (σ : Fin a → Fin n) (q : MvPolynomial (Fin a) v.integer)
    (hq : q ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer a) : rename σ q ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n := by
  have : Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer a ≤ (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n).comap (rename σ : _ →ₐ[v.integer] _).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨r, hr, rfl⟩
    show rename σ (C r) ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n
    rw [rename_C]
    exact Ideal.subset_span ⟨r, hr, rfl⟩
  exact this hq

theorem evalPoint_comp_rename {R : Type u} [CommRing R] {a n : ℕ} (Q : R →+* F) (s : Fin n → F)
    (σ : Fin a → Fin n) :
    (Desingularization.HenselianFunctions.evalPoint Q s).comp (rename σ : MvPolynomial (Fin a) R →ₐ[R] _).toRingHom = Desingularization.HenselianFunctions.evalPoint Q (fun i => s (σ i)) := by
  ext <;> simp [Desingularization.HenselianFunctions.evalPoint]

theorem groundField_toSubring_le_integer {e : ℕ} (ℓ : ParametrizedPointMap k v F e) : ℓ.gr.toSubring ≤ v.integer :=
  fun c hc => (Valuation.mem_integer_iff _ _).2 (ℓ.gr_ok.2 c hc)

theorem isPresentedFunctionWithResidue_rename {γ : Subfield K} (hle : γ.toSubring ≤ v.integer) {a n : ℕ} (σ : Fin a → Fin n)
    {g : (MvPolynomial (Fin a) v.integer →+* F) → F} {c : MvPolynomial (Fin a) v.integer}
    (hg : IsPresentedFunctionWithResidue (groundPolynomial γ v.integer a) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer a) g c) :
    IsPresentedFunctionWithResidue (groundPolynomial γ v.integer n) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n)
      (fun π => g (π.comp (rename σ : MvPolynomial (Fin a) v.integer →ₐ[v.integer] _).toRingHom)) (rename σ c) :=
  IsPresentedFunction.comp_ringHom _ (fun x hx => rename_mem_maximalIdealMvPolynomial σ x hx)
    (IsPresentedFunction.isGround_groundPolynomial_of_map_C hle le_rfl _ fun r => by
      show rename σ (C r) = C _
      rw [rename_C]; rfl) hg

variable [CompleteSpace F]

theorem exists_act_eq_isPresentedFunctionWithResidue {a n : ℕ} (ℓA : ParametrizedPointMap k v F a) (hA : PreservesGroundClass ℓA) (P₀ : K →ₐ[k] F)
    (hP₀ : IsIsometricPoint v P₀) (σA : Fin a → Fin n) (c : v.integer) :
    ∃ h : (MvPolynomial (Fin n) v.integer →+* F) → F,
      IsPresentedFunctionWithResidue (groundPolynomial ℓA.gr v.integer n) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n) h (C c) ∧
      ∀ P s, IsIsometricPoint v P → (∀ i, ‖s i‖ ≤ 1) →
        ℓA.act P (fun i => s (σA i)) c = h (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) := by
  by_cases hc : (c : K) = 0
  · have : c = 0 := Subtype.ext hc
    subst this
    exact ⟨fun _ => 0, IsPresentedFunction.congr (IsPresentedFunction.const (C 0)) fun π _ => by simp, fun P s _ _ => by simp⟩
  obtain ⟨c', -, g, hg, hact⟩ := ℓA.hf c hc
  have hc1 : v ((c' : K) - 1) < 1 := by
    have hs0 : ∀ i : Fin a, ‖(0 : Fin a → F) i‖ ≤ 1 := fun i => by simp
    have h1 := hA P₀ 0 hP₀ hs0 c hc
    rw [hact P₀ 0 hP₀ hs0] at h1
    have hPc : 0 < ‖P₀ c‖ := by
      refine norm_pos_iff.2 fun h0 => hc ?_
      exact (map_eq_zero_iff P₀ P₀.toRingHom.injective).1 h0
    have h2 : ‖g (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) 0) - 1‖ < 1 := by
      have e : P₀ c * g (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) 0) - P₀ c =
          P₀ c * (g (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) 0) - 1) := by ring
      rw [e, norm_mul] at h1
      exact (mul_lt_iff_lt_one_right hPc).1 h1
    have h3 := (IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hg _ (isAdmissible_evalPoint_restrictPoint hP₀ hs0)).1
    have h4 : ‖P₀ ((c' : K) - 1)‖ < 1 := by
      have e : Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) (0 : Fin a → F) (C c') = P₀ c' := by simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]
      rw [e] at h3
      rw [map_sub, map_one]
      exact Desingularization.AbsorbingWords.HahnSeriesApproximation.norm_sub_lt_of_lt_of_lt (by rw [norm_sub_rev]; exact h3) h2
    have h5 : ‖P₀ ((c' : K) - 1)‖₊ < 1 := h4
    rwa [hP₀ ((c' : K) - 1)] at h5
  refine ⟨fun π => π (C c) *
    g (π.comp (rename σA : MvPolynomial (Fin a) v.integer →ₐ[v.integer] _).toRingHom), ?_, ?_⟩
  · refine IsPresentedFunction.of_sub_mem (IsPresentedFunction.mul (IsPresentedFunction.const (C c)) (isPresentedFunctionWithResidue_rename (groundField_toSubring_le_integer ℓA) σA hg)) ?_
    rw [rename_C, ← map_mul, ← map_sub]
    refine Ideal.subset_span ⟨c * c' - c, ?_, rfl⟩
    have e : ((c * c' - c : v.integer) : K) = (c : K) * ((c' : K) - 1) := by push_cast; ring
    rw [e, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right c.2 (zero_le) hc1
  · intro P s hP hs
    rw [hact P _ hP (fun i => hs (σA i))]
    show _ = (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) (C c) * g ((Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s).comp _)
    rw [evalPoint_comp_rename]
    simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]

end Desingularization.LogResolution.AdditiveWords.LetterComposition

end GroundClassLetters

section LetterActionProduct

open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.LetterComposition
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [IsUltrametricDist F] [Algebra k F] [CompleteSpace F] [IsAlgClosed F]

theorem exists_act_act_eq_mul_isPresentedFunctionWithResidue {a b n : ℕ} (ℓA : ParametrizedPointMap k v F a) (ℓB : ParametrizedPointMap k v F b) (hA : PreservesGroundClass ℓA) (hg : ℓB.gr = ℓA.gr)
    (σA : Fin a → Fin n) (σB : Fin b → Fin n) (f : K) (hf : f ≠ 0) :
    ∃ c : v.integer, v (c : K) = 1 ∧ ∃ G : (MvPolynomial (Fin n) v.integer →+* F) → F,
      IsPresentedFunctionWithResidue (groundPolynomial ℓA.gr v.integer n) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n) G (C c) ∧ ∀ P s, IsIsometricPoint v P → (∀ i, ‖s i‖ ≤ 1) →
        ℓB.act (ℓA.act P (fun i => s (σA i))) (fun i => s (σB i)) f = P f * G (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) := by
  classical
  by_cases hex : ∃ P₀ : K →ₐ[k] F, IsIsometricPoint v P₀
  swap
  · exact ⟨1, by simp, fun _ => 1, IsPresentedFunction.congr (IsPresentedFunction.const (C 1)) (fun π _ => by simp),
      fun P _ hP _ => absurd ⟨P, hP⟩ hex⟩
  obtain ⟨P₀, hP₀⟩ := hex
  obtain ⟨cA, hcA, gA, hgA, hactA⟩ := ℓA.hf f hf
  obtain ⟨cB, hcB, gB, hgB, hactB⟩ := ℓB.hf f hf
  rw [hg] at hgB
  have hγ : IsFFiniteSubfield ℓA.gr := ℓA.gr_ok.1
  have hle : ℓA.gr.toSubring ≤ v.integer := groundField_toSubring_le_integer ℓA
  have : Fact (ringChar ℓA.gr).Prime := ⟨hγ.2.1⟩
  have := ringChar.charP ℓA.gr
  obtain ⟨D, ⟨t⟩⟩ := IsPresentedFunction.exists_taylorDatum_of_isFFiniteField (R := ℓA.gr) hγ
  let ι : ℓA.gr →+* MvPolynomial (Fin n) v.integer := C.comp (Subring.inclusion hle)
  letI : Algebra ℓA.gr (MvPolynomial (Fin n) v.integer) := ι.toAlgebra
  have ha : ∀ c : ℓA.gr, algebraMap ℓA.gr (MvPolynomial (Fin n) v.integer) c = C ⟨c, hle c.2⟩ := fun _ => rfl
  let ιB : ℓA.gr →+* MvPolynomial (Fin b) v.integer := C.comp (Subring.inclusion hle)
  letI : Algebra ℓA.gr (MvPolynomial (Fin b) v.integer) := ιB.toAlgebra
  have haB : ∀ c : ℓA.gr, algebraMap ℓA.gr (MvPolynomial (Fin b) v.integer) c = C ⟨c, hle c.2⟩ := fun _ => rfl
  choose h hh1 hh2 using exists_act_eq_isPresentedFunctionWithResidue ℓA hA P₀ hP₀ σA
  let σt : Fin D → (MvPolynomial (Fin n) v.integer →+* F) → F :=
    fun b' π => h ⟨t.s b', hle (t.s b').2⟩ π - π (ι (t.s b'))
  have hσt : ∀ b', IsPresentedFunctionWithResidue (groundPolynomial ℓA.gr v.integer n) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n) (σt b') 0 := fun b' => by
    have h0 := IsPresentedFunction.add (hh1 ⟨t.s b', hle (t.s b').2⟩)
      (IsPresentedFunction.neg (g := groundPolynomial ℓA.gr v.integer n) (I := Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n) (IsPresentedFunction.const (F := F) (ι (t.s b'))))
    have e : C (⟨t.s b', hle (t.s b').2⟩ : v.integer) + -ι (t.s b') = 0 := add_neg_cancel _
    rw [e] at h0
    exact IsPresentedFunction.congr h0 fun π _ => sub_eq_add_neg _ _
  have hsm : ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n) π → ∀ b', ‖σt b' π‖ < 1 := fun π hπ b' => by
    have := (IsPresentedFunction.norm_sub_lt_one_and_norm_le_one (hσt b') π hπ).1
    rwa [map_zero, sub_zero] at this
  have hexu : ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n) π →
      ∃! χ : ℓA.gr →+* F, IsTwist t (π.comp ι) (fun b' => σt b' π) χ := fun π hπ =>
    twistExistsUnique t F _ _ (fun c => hπ.1 _) (hsm π hπ)
  let χ : (MvPolynomial (Fin n) v.integer →+* F) → (ℓA.gr →+* F) := fun π =>
    if hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n) π then (hexu π hπ).exists.choose else π.comp ι
  have hχ : ∀ π (hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n) π), IsTwist t (π.comp ι) (fun b' => σt b' π) (χ π) :=
    fun π hπ => by simp only [χ, dif_pos hπ]; exact (hexu π hπ).exists.choose_spec
  have hσH : ∀ b', HenselianFunctions.IsPresentedFunctionWithResidue ℓA.gr (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n) (σt b') 0 := fun b' =>
    (IsPresentedFunction.groundPolynomial_iff_overField hγ hle ha).1 (hσt b')
  have hχc : ∀ c : ℓA.gr, HenselianFunctions.IsPresentedFunctionWithResidue ℓA.gr (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n) (fun π => χ π c)
      (algebraMap ℓA.gr (MvPolynomial (Fin n) v.integer) c) := by
    intro c
    have h1 := Desingularization.LogResolution.ThickLocalUniformization.henselValues.isPresentedFunctionWithResidue_tsum (κ := ℓA.gr) (I := Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n) (F := F) t (fun b' => σt b')
      (fun _ => 0) (fun _ => Ideal.zero_mem _) hσH (t.T c)
    rw [t.const] at h1
    refine (IsPresentedFunction.groundPolynomial_iff_overField hγ hle ha).1 (IsPresentedFunction.congr ((IsPresentedFunction.groundPolynomial_iff_overField hγ hle ha).2 h1) fun π hπ => ?_)
    exact Desingularization.LogResolution.ThickLocalUniformization.henselValues.apply_eq_tsum_taylorMap_of_isTwist t (π.comp ι) (fun c => hπ.1 _) _ (hsm π hπ) _ (hχ π hπ) c
  have hσe : ∀ π (hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n) π),
      (fun b' => χ π (t.s b') - π (algebraMap ℓA.gr (MvPolynomial (Fin n) v.integer) (t.s b'))) =
        fun b' => σt b' π := fun π hπ => funext fun b' => by
    rw [(hχ π hπ).1 b']
    show (π.comp ι) (t.s b') + σt b' π - π (ι (t.s b')) = σt b' π
    rw [RingHom.comp_apply]; ring
  have h3 : ∀ b', HenselianFunctions.IsPresentedFunctionWithResidue ℓA.gr (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n)
      (fun π => χ π (t.s b') - π (algebraMap ℓA.gr (MvPolynomial (Fin n) v.integer) (t.s b'))) 0 := fun b' =>
    (IsPresentedFunction.groundPolynomial_iff_overField hγ hle ha).1 (IsPresentedFunction.congr (hσt b') fun π hπ => congrFun (hσe π hπ) b')
  have h4 : ∀ π, Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n) π → IsTwist t (π.comp (algebraMap ℓA.gr _))
      (fun b' => χ π (t.s b') - π (algebraMap ℓA.gr (MvPolynomial (Fin n) v.integer) (t.s b'))) (χ π) :=
    fun π hπ => by rw [hσe π hπ]; exact hχ π hπ
  let ev : MvPolynomial (v.integer ⊕ Fin b) ℓA.gr →ₐ[ℓA.gr] MvPolynomial (Fin b) v.integer :=
    aeval (Sum.elim (fun c => C c) X)
  have hs : Function.Surjective ev.toRingHom := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r => exact ⟨X (Sum.inl r), by simp [ev]⟩
    | add p q hp hq =>
      obtain ⟨p', hp'⟩ := hp
      obtain ⟨q', hq'⟩ := hq
      exact ⟨p' + q', by rw [map_add, hp', hq']⟩
    | mul_X p i hp =>
      obtain ⟨p', hp'⟩ := hp
      exact ⟨p' * X (Sum.inr i), by rw [map_mul, hp']; simp [ev]⟩
  obtain ⟨f', hf'1, hf'2⟩ := Desingularization.LogResolution.ThickLocalUniformization.henselValues.exists_isPresentedFunctionWithResidue_comap (κ := ℓA.gr) (A := MvPolynomial (Fin b) v.integer)
    (I := Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer b) (F := F) ev.toRingHom hs (fun c => ev.commutes c)
    ((IsPresentedFunction.groundPolynomial_iff_overField hγ hle haB).1 hgB) (X (Sum.inl cB)) (by simp [ev])
  let fi : v.integer ⊕ Fin b → (MvPolynomial (Fin n) v.integer →+* F) → F :=
    Sum.elim (fun c π => h c π) (fun j π => π (X (σB j)))
  let ai : v.integer ⊕ Fin b → MvPolynomial (Fin n) v.integer := Sum.elim (fun c => C c) (fun j => X (σB j))
  have hfi : ∀ i, HenselianFunctions.IsPresentedFunctionWithResidue ℓA.gr (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n) (fi i) (ai i) := by
    rintro (c | j)
    · exact (IsPresentedFunction.groundPolynomial_iff_overField hγ hle ha).1 (hh1 c)
    · exact (IsPresentedFunction.groundPolynomial_iff_overField hγ hle ha).1 (IsPresentedFunction.const _)
  have key : (aeval ai : MvPolynomial (v.integer ⊕ Fin b) ℓA.gr →ₐ[ℓA.gr] MvPolynomial (Fin n) v.integer).toRingHom =
      (rename σB : MvPolynomial (Fin b) v.integer →ₐ[v.integer] MvPolynomial (Fin n) v.integer).toRingHom.comp
        ev.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [ev, ha, haB] <;> rfl
    · rintro (c | j)
      · simp [ev, ai]
      · simp [ev, ai]
  have hJ : ∀ b' ∈ (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer b).comap ev.toRingHom, aeval ai b' ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n := by
    intro b' hb'
    have e : aeval ai b' = rename σB (ev b') := congrArg (fun φ => φ b') key
    rw [e]; exact rename_mem_maximalIdealMvPolynomial σB _ hb'
  have hcomp := Desingularization.LogResolution.ThickLocalUniformization.henselValues.isPresentedFunctionWithResidue_comp_eval₂Hom (κ := ℓA.gr) (A := MvPolynomial (Fin n) v.integer)
    (I := Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n) (F := F) t χ hχc h3 h4 fi ai hfi _ hJ f' _ hf'1
  refine ⟨cA * cB, by simp [hcA, hcB], fun π => gA (π.comp (rename σA :
      MvPolynomial (Fin a) v.integer →ₐ[v.integer] _).toRingHom) * f' (eval₂Hom (χ π) fun i => fi i π), ?_, ?_⟩
  · have := IsPresentedFunction.mul (isPresentedFunctionWithResidue_rename hle σA hgA) ((IsPresentedFunction.groundPolynomial_iff_overField hγ hle ha).2 hcomp)
    have e : rename σA (C cA : MvPolynomial (Fin a) v.integer) *
        aeval ai (X (Sum.inl cB) : MvPolynomial (v.integer ⊕ Fin b) ℓA.gr) =
        (C (cA * cB) : MvPolynomial (Fin n) v.integer) := by
      simp [ai, rename_C]
    rw [e] at this; exact this
  · intro P s hP hs
    have hsA : ∀ i, ‖s (σA i)‖ ≤ 1 := fun i => hs _
    have hsB : ∀ i, ‖s (σB i)‖ ≤ 1 := fun i => hs _
    have hQ := isIsometricPoint_of_sameGraded hP (hA P _ hP hsA)
    have hπ := isAdmissible_evalPoint_restrictPoint hP hs
    obtain ⟨θ, hθ, hθc⟩ := ℓA.lnk P _ hP hsA
    have hχQ : χ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) =
        ((ℓA.act P (fun i => s (σA i)) : K →+* F)).comp ℓA.gr.subtype := by
      refine (hexu _ hπ).unique (hχ _ hπ) ⟨fun b' => ?_, θ, hθ, fun c => ?_⟩
      · have e := hh2 ⟨t.s b', hle (t.s b').2⟩ P s hP hs
        show (ℓA.act P (fun i => s (σA i))) (t.s b') = (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) (ι (t.s b')) +
          (h ⟨t.s b', hle (t.s b').2⟩ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) - (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) (ι (t.s b')))
        rw [← e]; ring
      · have e : (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) (ι c) = P c := by simp [ι, Desingularization.HenselianFunctions.evalPoint, restrictPoint] <;> rfl
        show ‖(ℓA.act P (fun i => s (σA i))) c - (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) (ι c)‖ ≤ θ
        rw [e]; exact hθc c c.2
    have hT : (eval₂Hom (χ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s)) fun i => fi i (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s)) =
        (Desingularization.HenselianFunctions.evalPoint (restrictPoint (ℓA.act P (fun i => s (σA i))) v.integer) (fun i => s (σB i))).comp ev.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        rw [coe_eval₂Hom, eval₂_C, hχQ]
        show _ = (Desingularization.HenselianFunctions.evalPoint (restrictPoint (ℓA.act P (fun i => s (σA i))) v.integer) (fun i => s (σB i))) (ev (C r))
        rw [MvPolynomial.aeval_C]
        show _ = (Desingularization.HenselianFunctions.evalPoint (restrictPoint (ℓA.act P (fun i => s (σA i))) v.integer) (fun i => s (σB i))) (C _)
        simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint] <;> rfl
      · rintro (c | j)
        · rw [coe_eval₂Hom, eval₂_X]
          show h c _ = _
          rw [← hh2 c P s hP hs]
          simp [ev, Desingularization.HenselianFunctions.evalPoint, restrictPoint]
        · rw [coe_eval₂Hom, eval₂_X]
          simp [fi, ev, Desingularization.HenselianFunctions.evalPoint]
    show _ = P f * (gA ((Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s).comp _) *
      f' (eval₂Hom (χ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s)) fun i => fi i (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s)))
    rw [hT, hf'2 _ (isAdmissible_evalPoint_restrictPoint hQ hsB), evalPoint_comp_rename, hactB _ _ hQ hsB, hactA P _ hP hsA]
    ring

end Desingularization.LogResolution.AdditiveWords.LetterComposition

end LetterActionProduct
