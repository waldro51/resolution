module

public import Desingularization.LogResolution.HahnFieldEmbeddings.PolynomialNormEstimates
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.EquivariantLipschitzLetters
public import Desingularization.HahnEmbedding.HahnSeriesAlgClosed

@[expose] public section

section LetterActionProduct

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

end LetterActionProduct

section LetterLipschitzBounds

open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.LetterComposition
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.HenselianFunctions.IsHenselianFunction Desingularization.LogResolution.AdditiveWords.EvalNormBounds

universe u

section
variable {A : Type u} [CommRing A] {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem norm_map_det_jacobian_approxRoot_eq_one {I : Ideal A} (p : Desingularization.HenselianFunctions.SquareSystemWithApproxRoot A I) (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) :
    ‖π (Desingularization.HenselianFunctions.jacobian p.G p.y₀).det‖ = 1 := by
  obtain ⟨u, hu⟩ := p.hJ
  have h1 := hπ.2 _ hu
  have h2 : ‖π u * π (Desingularization.HenselianFunctions.jacobian p.G p.y₀).det‖ = 1 := Desingularization.HenselianFunctions.IsHenselianFunction.norm_eq_one_of_norm_sub_one_lt_one (by simpa using h1)
  rw [norm_mul] at h2
  refine le_antisymm (hπ.1 _) ?_
  calc (1 : ℝ) = ‖π u‖ * ‖π (Desingularization.HenselianFunctions.jacobian p.G p.y₀).det‖ := h2.symm
    _ ≤ 1 * ‖π (Desingularization.HenselianFunctions.jacobian p.G p.y₀).det‖ := mul_le_mul_of_nonneg_right (hπ.1 _) (norm_nonneg _)
    _ = _ := one_mul _

theorem norm_det_jacobian_eval_eq_one_of_isHenselSolution {I : Ideal A} (p : Desingularization.HenselianFunctions.SquareSystemWithApproxRoot A I) (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (y : Fin p.m → F)
    (hy : p.IsHenselSolution π y) : ‖(Matrix.of fun i j => eval₂ π y (pderiv j (p.G i))).det‖ = 1 := by
  let D : Matrix (Fin p.m) (Fin p.m) (MvPolynomial (Fin p.m) A) := Matrix.of fun i j => pderiv j (p.G i)
  have e1 : (Matrix.of fun i j => eval₂ π y (pderiv j (p.G i))).det = eval₂Hom π y D.det := by
    rw [RingHom.map_det]; rfl
  have e2 : π (Desingularization.HenselianFunctions.jacobian p.G p.y₀).det = eval₂ π (fun i => π (p.y₀ i)) D.det := by
    rw [Desingularization.HenselianFunctions.IsHenselianFunction.eval₂_map_eq_aeval]
    congr 1
    rw [← AlgHom.coe_toRingHom, RingHom.map_det]; rfl
  obtain ⟨-, h3⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.norm_eval₂_le_one_and_sub_lt_one π hπ.1 y (fun i => π (p.y₀ i)) (Desingularization.HenselianFunctions.IsHenselianFunction.norm_le_one_of_isHenselSolution hπ hy) (fun _ => hπ.1 _)
    hy.2 D.det
  rw [← e2] at h3
  rw [e1, coe_eval₂Hom, norm_eq_of_norm_sub_lt (h3.trans_le (norm_map_det_jacobian_approxRoot_eq_one p π hπ).ge),
    norm_map_det_jacobian_approxRoot_eq_one p π hπ]

theorem norm_sub_le_of_isHenselSolution {I : Ideal A} (p : Desingularization.HenselianFunctions.SquareSystemWithApproxRoot A I) (π π' : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (hπ' : Desingularization.HenselianFunctions.IsAdmissible I π')
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hd : ∀ a, ‖π' a - π a‖ ≤ θ) (y y' : Fin p.m → F)
    (hy : p.IsHenselSolution π y) (hy' : p.IsHenselSolution π' y') (i : Fin p.m) : ‖y' i - y i‖ ≤ θ := by
  by_contra hc
  push Not at hc
  obtain ⟨i₁, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => ‖y' j - y j‖)
    ⟨i, Finset.mem_univ _⟩
  set r := ‖y' i₁ - y i₁‖ with hr
  have hri : θ < r := hc.trans_le (hmax i (Finset.mem_univ _))
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := by
    have e : y' i₁ - y i₁ = (y' i₁ - π' (p.y₀ i₁)) + (π' (p.y₀ i₁) - π (p.y₀ i₁)) +
        (π (p.y₀ i₁) - y i₁) := by ring
    rw [hr, e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hy'.2 i₁) ((hd _).trans_lt hθ1))) ?_)
    rw [norm_sub_rev]; exact hy.2 i₁
  have hδ : ∀ j, ‖(y' - y) j‖ ≤ r := fun j => hmax j (Finset.mem_univ _)
  have hyb := Desingularization.HenselianFunctions.IsHenselianFunction.norm_le_one_of_isHenselSolution hπ hy
  have hy'b := Desingularization.HenselianFunctions.IsHenselianFunction.norm_le_one_of_isHenselSolution hπ' hy'
  have ht0 : 0 ≤ max θ (r * r) := le_max_of_le_left hθ
  have key : ∀ j, ‖(Matrix.of fun i j => eval₂ π y (pderiv j (p.G i))).mulVec (y' - y) j‖ ≤
      max θ (r * r) := by
    intro j
    obtain ⟨n, hn, e⟩ := exists_eval₂_add_eq_taylor π hπ.1 y (y' - y) hyb hr0 hr1.le hδ (p.G j)
    rw [add_sub_cancel, hy.1 j, zero_add] at e
    have h3 : ‖eval₂ π y' (p.G j)‖ ≤ θ := by
      have := norm_eval₂_sub_eval₂_le π' π hπ'.1 y' y' hy'b hy'b (fun a => by rw [norm_sub_rev]; exact hd a)
        (fun _ => by simpa using hθ) (p.G j)
      rwa [hy'.1 j, sub_zero] at this
    have h4 : ‖∑ l, n l * (y' - y) l‖ ≤ r * r := norm_sum_le_of_forall_norm_le _ _ (mul_nonneg hr0 hr0)
      fun l _ => by rw [norm_mul]; exact mul_le_mul (hn l) (hδ l) (norm_nonneg _) hr0
    have e2 : (Matrix.of fun i j => eval₂ π y (pderiv j (p.G i))).mulVec (y' - y) j =
        eval₂ π y' (p.G j) - ∑ l, n l * (y' - y) l := by
      rw [e, Matrix.mulVec, dotProduct]
      simp only [Matrix.of_apply, add_mul, Finset.sum_add_distrib]; ring
    rw [e2, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max h3 ?_)
    rwa [norm_neg]
  have hM : ∀ i j, ‖(Matrix.of fun i j => eval₂ π y (pderiv j (p.G i))) i j‖ ≤ 1 :=
    fun i j => Desingularization.HenselianFunctions.Overconvergence.norm_eval₂_le_one π hπ.1 y hyb _
  have := norm_le_of_norm_mulVec_le _ hM (norm_det_jacobian_eval_eq_one_of_isHenselSolution p π hπ y hy) (y' - y) ht0 key i₁
  have hlt : max θ (r * r) < r := max_lt hri (mul_lt_of_lt_one_left (hθ.trans_lt hri) hr1)
  exact absurd this (not_le.2 (hr ▸ hlt))

theorem norm_sub_le_of_isHenselianFunctionWithResidue [CompleteSpace F] {I : Ideal A} {f : (A →+* F) → F} {a : A} (hf : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I f a)
    (π π' : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (hπ' : Desingularization.HenselianFunctions.IsAdmissible I π') {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hd : ∀ a, ‖π' a - π a‖ ≤ θ) : ‖f π' - f π‖ ≤ θ := by
  obtain ⟨p, z, -, hz⟩ := hf
  obtain ⟨y, hy, -⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution p π hπ
  obtain ⟨y', hy', -⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution p π' hπ'
  rw [hz π hπ y hy, hz π' hπ' y' hy']
  exact norm_eval₂_sub_eval₂_le π π' hπ.1 y y' (Desingularization.HenselianFunctions.IsHenselianFunction.norm_le_one_of_isHenselSolution hπ hy) (Desingularization.HenselianFunctions.IsHenselianFunction.norm_le_one_of_isHenselSolution hπ' hy') hd
    (norm_sub_le_of_isHenselSolution p π π' hπ hπ' hθ hθ1 hd y y' hy hy') z

end

section
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall
variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] {I : Ideal A}
  {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

theorem norm_seriesValue_sub_le (P : HenselianFunctions.ImplicitPresentation κ I) (π π' : A →+* F) (hπ : ∀ a, ‖π a‖ ≤ 1) (hπ' : ∀ a, ‖π' a‖ ≤ 1)
    {θ : ℝ} (hθ : 0 ≤ θ) (hd : ∀ a, ‖π' a - π a‖ ≤ θ) (w : Fin P.m → F) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hw : ∀ l i, ‖w (P.arg l i)‖ ≤ R) (l : Fin P.r) : ‖P.seriesValue π' w l - P.seriesValue π w l‖ ≤ θ := by
  have hb : ∀ (ρ : A →+* F), (∀ a, ‖ρ a‖ ≤ 1) → ∀ d : Fin (P.n l) →₀ ℕ,
      ‖ρ (algebraMap κ A (P.φ l d)) * ∏ i, w (P.arg l i) ^ d i‖ ≤ R ^ (∑ b, d b) := fun ρ hρ d => by
    have := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_mul_le_of_le (hρ (algebraMap κ A (P.φ l d))) (TaylorHom.norm_monomialValue_le (fun i => w (P.arg l i)) R (hw l) d)
      zero_le_one
    rw [one_mul] at this; exact this
  have hsum : ∀ (ρ : A →+* F), (∀ a, ‖ρ a‖ ≤ 1) →
      Summable fun d : Fin (P.n l) →₀ ℕ => ρ (algebraMap κ A (P.φ l d)) * ∏ i, w (P.arg l i) ^ d i :=
    fun ρ hρ => by
      apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      have h1 : Filter.Tendsto (fun n : Fin (P.n l) →₀ ℕ => R ^ (∑ b, n b)) Filter.cofinite (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hR0.le hR1).comp (TaylorHom.tendsto_sum_degree_cofinite_atTop _)
      exact squeeze_zero_norm (hb ρ hρ) h1
  have e := ((hsum π' hπ').hasSum.sub (hsum π hπ).hasSum).tsum_eq
  unfold HenselianFunctions.ImplicitPresentation.seriesValue
  rw [← e]
  refine TaylorHom.norm_tsum_le_of_forall_le _ θ hθ fun d => ?_
  rw [← sub_mul, norm_mul]
  have hp : ‖∏ i, w (P.arg l i) ^ d i‖ ≤ 1 := by
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ((hw l i).trans hR1.le)
  calc _ ≤ θ * 1 := mul_le_mul (hd _) hp (norm_nonneg _) hθ
    _ = θ := mul_one θ

theorem norm_sub_le_of_isSolutionAt (P : HenselianFunctions.ImplicitPresentation κ I) (π π' : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (hπ' : Desingularization.HenselianFunctions.IsAdmissible I π')
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hd : ∀ a, ‖π' a - π a‖ ≤ θ) (y y' : Fin P.m → F)
    (hy : P.IsSolutionAt π y) (hy' : P.IsSolutionAt π' y') :
    (∀ a, ‖y' a - y a‖ ≤ θ) ∧ ∀ l, ‖P.seriesValue π' y' l - P.seriesValue π y l‖ ≤ θ := by
  classical
  set c : Fin P.m → F := fun a => π (P.y₀ a) with hc
  obtain ⟨R₀, hR₀a, hR₀b, hR₀c⟩ := exists_half_le_lt_one_forall_le
    (fun s : (Σ l : Fin P.r, Fin (P.n l)) ⊕ Fin P.m => Sum.elim
      (fun li : (Σ l : Fin P.r, Fin (P.n l)) => ‖π (P.y₀ (P.arg li.1 li.2))‖)
      (fun k => ‖π (aeval (residuePoint P) (P.G k))‖) s)
    (fun s => by
      rcases s with ⟨l, i⟩ | k
      · exact hπ.2 _ (P.harg l i)
      · exact hπ.2 _ (P.hG k))
  have hyc : ‖y - c‖ < 1 := (pi_norm_lt_iff one_pos).2 fun a => by simpa [hc] using hy.2 a
  have hy'c : ‖y' - c‖ < 1 := (pi_norm_lt_iff one_pos).2 fun a => by
    have e : (y' - c) a = (y' a - π' (P.y₀ a)) + (π' (P.y₀ a) - π (P.y₀ a)) := by simp [hc]
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hy'.2 a) ((hd _).trans_lt hθ1))
  set R := max R₀ (max ‖y - c‖ ‖y' - c‖) with hRdef
  have hR1 : R < 1 := max_lt hR₀b (max_lt hyc hy'c)
  have hR0 : 0 < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have harg : ∀ l i, ‖π (P.y₀ (P.arg l i))‖ ≤ R := fun l i =>
    (hR₀c (Sum.inl ⟨l, i⟩)).trans (le_max_left _ _)
  have hyR : ‖y - c‖ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hy'R : ‖y' - c‖ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hball : ∀ w : Fin P.m → F, ‖w - c‖ ≤ R → (∀ a, ‖w a‖ ≤ 1) ∧ ∀ l i, ‖w (P.arg l i)‖ ≤ R :=
    fun w hw => ⟨fun a => by
      have : w a = (w - c) a + c a := by simp
      rw [this]; exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_add_le_of_le ((norm_apply_le _ _).trans (hw.trans hR1.le)) (hπ.1 _),
      fun l i => by
      have : w (P.arg l i) = (w - c) (P.arg l i) + c (P.arg l i) := by simp
      rw [this]; exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_add_le_of_le ((norm_apply_le _ _).trans hw) (harg l i)⟩
  have gphi : ∀ (ρ : A →+* F), (∀ a, ‖ρ a‖ ≤ 1) → ∀ l, IsGoodOnBall c R (fun w => P.seriesValue ρ w l)
      (ρ (algebraMap κ A (P.φ l 0)))
      (fun b => ∑ i, if P.arg l i = b then ρ (algebraMap κ A (P.φ l (Finsupp.single i 1))) else 0) :=
    fun ρ hρ l => isGoodOnBall_tsum_monomial hR0 hR1 (P.arg l) (fun d => ρ (algebraMap κ A (P.φ l d))) (fun d => hρ _) (harg l)
  have phib : ∀ (ρ : A →+* F), (∀ a, ‖ρ a‖ ≤ 1) → ∀ w : Fin P.m → F, ‖w - c‖ ≤ R → ∀ l,
      ‖P.seriesValue ρ w l‖ ≤ 1 := fun ρ hρ w hw l => by
    have h1 := (gphi ρ hρ l).2.2.1 w hw
    have : P.seriesValue ρ w l = (P.seriesValue ρ w l - ρ (algebraMap κ A (P.φ l 0))) + ρ (algebraMap κ A (P.φ l 0)) := by ring
    rw [this]; exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_add_le_of_le (h1.trans hR1.le) (hρ _)
  let M : Matrix (Fin P.m) (Fin P.m) A := Matrix.of fun j a => residualDerivative P a (P.G j)
  let J₀ : Matrix (Fin P.m) (Fin P.m) F := π.mapMatrix M
  have hJ₀ : ∀ i j, ‖J₀ i j‖ ≤ 1 := fun i j => hπ.1 _
  have hdet : ‖J₀.det‖ = 1 := by
    obtain ⟨u, hu⟩ := P.hJ
    have hu' : u * M.det - 1 ∈ I := hu
    have h1 : ‖π u * π M.det‖ = 1 := Desingularization.HenselianFunctions.IsHenselianFunction.norm_eq_one_of_norm_sub_one_lt_one (by have := hπ.2 _ hu'; simpa using this)
    rw [norm_mul] at h1
    have e : J₀.det = π M.det := (RingHom.map_det π M).symm
    rw [e]
    refine le_antisymm (hπ.1 _) ?_
    calc (1 : ℝ) = ‖π u‖ * ‖π M.det‖ := h1.symm
      _ ≤ 1 * ‖π M.det‖ := mul_le_mul_of_nonneg_right (hπ.1 _) (norm_nonneg _)
      _ = _ := one_mul _
  have hH : ∀ k, ‖eval₂ π (Sum.elim y' (P.seriesValue π y')) (P.G k)‖ ≤ θ := fun k => by
    have hb' := hball y' hy'R
    have := norm_eval₂_sub_eval₂_le π π' hπ.1 (Sum.elim y' (P.seriesValue π y')) (Sum.elim y' (P.seriesValue π' y'))
      (fun s => by rcases s with a | l; exacts [hb'.1 a, phib π hπ.1 y' hy'R l])
      (fun s => by rcases s with a | l; exacts [hb'.1 a, phib π' hπ'.1 y' hy'R l]) hd
      (fun s => by
        rcases s with a | l
        · simpa using hθ
        · exact norm_seriesValue_sub_le P π π' hπ.1 hπ'.1 hθ hd y' hR0 hR1 hb'.2 l) (P.G k)
    rw [hy'.1 k, zero_sub, norm_neg] at this
    exact this
  set δ := y' - y with hδdef
  have key : ∀ k, ‖J₀.mulVec δ k‖ ≤ max θ (R * ‖δ‖) := fun k => by
    have g := (isGoodOnBall_eval₂_seriesValue P π hπ hR0 hR1 harg (P.G k)).2.2.2 y' y hy'R hyR
    have e : J₀.mulVec δ k = ∑ a, π (residualDerivative P a (P.G k)) * (y' a - y a) := by
      simp [J₀, M, Matrix.mulVec, dotProduct, δ]
    have e2 : J₀.mulVec δ k = eval₂ π (Sum.elim y' (P.seriesValue π y')) (P.G k) -
        (eval₂ π (Sum.elim y' (P.seriesValue π y')) (P.G k) - eval₂ π (Sum.elim y (P.seriesValue π y)) (P.G k) -
          ∑ a, π (residualDerivative P a (P.G k)) * (y' a - y a)) := by
      rw [e, hy.1 k]; ring
    rw [e2]
    exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_sub_le_of_le ((hH k).trans (le_max_left _ _)) (g.trans (le_max_right _ _))
  have hδa : ∀ a, ‖δ a‖ ≤ max θ (R * ‖δ‖) := fun a =>
    norm_le_of_norm_mulVec_le J₀ hJ₀ hdet δ (le_max_of_le_left hθ) key a
  have hδ : ‖δ‖ ≤ θ := by
    have h1 : ‖δ‖ ≤ max θ (R * ‖δ‖) := (pi_norm_le_iff_of_nonneg (le_max_of_le_left hθ)).2 hδa
    rcases le_total θ (R * ‖δ‖) with h | h
    · rw [max_eq_right h] at h1
      have : ‖δ‖ = 0 := by nlinarith [norm_nonneg δ]
      rw [this]; exact hθ
    · rwa [max_eq_left h] at h1
  refine ⟨fun a => (norm_apply_le δ a).trans hδ, fun l => ?_⟩
  have e : P.seriesValue π' y' l - P.seriesValue π y l =
      (P.seriesValue π' y' l - P.seriesValue π y' l) + (P.seriesValue π y' l - P.seriesValue π y l) := by ring
  rw [e]
  refine Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_add_le_of_le (norm_seriesValue_sub_le P π π' hπ.1 hπ'.1 hθ hd y' hR0 hR1 (hball y' hy'R).2 l) ?_
  have g := (gphi π hπ.1 l).2.2.2 y' y hy'R hyR
  have hlin : ‖∑ b, (∑ i, if P.arg l i = b then π (algebraMap κ A (P.φ l (Finsupp.single i 1))) else 0) *
      (y' b - y b)‖ ≤ ‖y' - y‖ := by
    have := norm_sum_mul_le (fun b => ∑ i, if P.arg l i = b then π (algebraMap κ A (P.φ l (Finsupp.single i 1))) else 0)
      zero_le_one (fun b => (gphi π hπ.1 l).2.1 b) (y' - y)
    simpa using this
  have e3 : P.seriesValue π y' l - P.seriesValue π y l = (P.seriesValue π y' l - P.seriesValue π y l -
      ∑ b, (∑ i, if P.arg l i = b then π (algebraMap κ A (P.φ l (Finsupp.single i 1))) else 0) * (y' b - y b)) +
      ∑ b, (∑ i, if P.arg l i = b then π (algebraMap κ A (P.φ l (Finsupp.single i 1))) else 0) * (y' b - y b) := by
    ring
  rw [e3]
  refine Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_add_le_of_le (g.trans ?_) (hlin.trans hδ)
  calc R * ‖y' - y‖ ≤ 1 * ‖y' - y‖ := mul_le_mul_of_nonneg_right hR1.le (norm_nonneg _)
    _ = ‖y' - y‖ := one_mul _
    _ ≤ θ := hδ

theorem norm_sub_le_of_implicit_isPresentedFunctionWithResidue {f : (A →+* F) → F} {a : A} (hf : HenselianFunctions.IsPresentedFunctionWithResidue κ I f a) (π π' : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π)
    (hπ' : Desingularization.HenselianFunctions.IsAdmissible I π') {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hd : ∀ a, ‖π' a - π a‖ ≤ θ) :
    ‖f π' - f π‖ ≤ θ := by
  obtain ⟨P, z, -, hz⟩ := hf
  obtain ⟨y, hy, -⟩ := existsUnique_isSolutionAt_of_isAdmissible P π hπ
  obtain ⟨y', hy', -⟩ := existsUnique_isSolutionAt_of_isAdmissible P π' hπ'
  obtain ⟨h1, h2⟩ := norm_sub_le_of_isSolutionAt P π π' hπ hπ' hθ hθ1 hd y y' hy hy'
  rw [hz π hπ y hy, hz π' hπ' y' hy']
  have hbd : ∀ (ρ : A →+* F), Desingularization.HenselianFunctions.IsAdmissible I ρ → ∀ w, P.IsSolutionAt ρ w → ∀ s, ‖Sum.elim w (P.seriesValue ρ w) s‖ ≤ 1 :=
    fun ρ hρ w hw s => by
      obtain ⟨v, hv, -⟩ := existsUnique_isSolutionAt_of_isAdmissible P ρ hρ
      rcases s with b | l
      · have : w b = (w b - ρ (P.y₀ b)) + ρ (P.y₀ b) := by ring
        show ‖w b‖ ≤ 1
        rw [this]; exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_add_le_of_le (hw.2 b).le (hρ.1 _)
      · exact (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.RingOperations.norm_seriesValue_le_one_and_sub_lt_one P hρ w hw.2 l).1
  exact norm_eval₂_sub_eval₂_le π π' hπ.1 _ _ (hbd π hπ y hy) (hbd π' hπ' y' hy') hd (fun s => by
    rcases s with b | l
    · exact h1 b
    · exact h2 l) z

end

theorem norm_sub_le_of_isPresentedFunctionWithResidue {A : Type u} [CommRing A] {g : Subring A} {I : Ideal A} {F : Type u} [NormedField F]
    [IsUltrametricDist F] [CompleteSpace F] {f : (A →+* F) → F} {a : A} (hf : IsPresentedFunctionWithResidue g I f a)
    (π π' : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (hπ' : Desingularization.HenselianFunctions.IsAdmissible I π') {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hd : ∀ a, ‖π' a - π a‖ ≤ θ) : ‖f π' - f π‖ ≤ θ := by
  by_cases h : Desingularization.LogResolution.PushedBall.IsGround g
  · letI : Field g := h.1.toField
    exact norm_sub_le_of_implicit_isPresentedFunctionWithResidue ((IsPresentedFunction.iff_overGroundField_of_isGround h).1 hf) π π' hπ hπ' hθ hθ1 hd
  · exact norm_sub_le_of_isHenselianFunctionWithResidue ((IsPresentedFunction.iff_isHenselianFunctionWithResidue_of_not_isGround h).1 hf) π π' hπ hπ' hθ hθ1 hd

end Desingularization.LogResolution.AdditiveWords.LetterComposition

end LetterLipschitzBounds

open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.LetterComposition
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [IsUltrametricDist F] [Algebra k F]

def IsInverse {e : ℕ} (ℓ ℓi : ParametrizedPointMap k v F e) : Prop :=
  ∀ P s, IsIsometricPoint v P → (∀ i, ‖s i‖ ≤ 1) → ℓi.act (ℓ.act P s) s = P ∧ ℓ.act (ℓi.act P s) s = P

noncomputable def idLetter (γ : Subfield K) (hγ : IsFFiniteSubfield γ ∧ ∀ c ∈ γ, v c ≤ 1) (e : ℕ) : ParametrizedPointMap k v F e where
  act P _ := P
  gr := γ
  gr_ok := hγ
  lnk _ _ _ _ := ⟨0, zero_lt_one, fun c _ => by simp⟩
  hf _ _ := ⟨1, by simp, fun _ => 1, IsPresentedFunction.congr (IsPresentedFunction.const (C 1)) (fun π _ => by simp), fun P s _ _ => by simp⟩

variable [CompleteSpace F]

noncomputable def compLetter [IsAlgClosed F] {a b n : ℕ} (ℓA : ParametrizedPointMap k v F a) (ℓB : ParametrizedPointMap k v F b) (hA : PreservesGroundClass ℓA)
    (hg : ℓB.gr = ℓA.gr) (σA : Fin a → Fin n) (σB : Fin b → Fin n) : ParametrizedPointMap k v F n where
  act P s := ℓB.act (ℓA.act P (fun i => s (σA i))) (fun i => s (σB i))
  gr := ℓA.gr
  gr_ok := ℓA.gr_ok
  lnk P s hP hs := by
    have hsA : ∀ i, ‖s (σA i)‖ ≤ 1 := fun i => hs _
    have hsB : ∀ i, ‖s (σB i)‖ ≤ 1 := fun i => hs _
    obtain ⟨θA, hA1, hA2⟩ := ℓA.lnk P _ hP hsA
    obtain ⟨θB, hB1, hB2⟩ := ℓB.lnk _ _ (isIsometricPoint_of_sameGraded hP (hA P _ hP hsA)) hsB
    refine ⟨max θB θA, max_lt hB1 hA1, fun c hc => ?_⟩
    have e : ℓB.act (ℓA.act P (fun i => s (σA i))) (fun i => s (σB i)) c - P c =
        (ℓB.act (ℓA.act P (fun i => s (σA i))) (fun i => s (σB i)) c - ℓA.act P (fun i => s (σA i)) c) +
          (ℓA.act P (fun i => s (σA i)) c - P c) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le_max (hB2 c (by rw [hg]; exact hc)) (hA2 c hc))
  hf f hf := exists_act_act_eq_mul_isPresentedFunctionWithResidue ℓA ℓB hA hg σA σB f hf

theorem sameGraded_trans {P Q R : K →ₐ[k] F} (h1 : Desingularization.AbsorbingWords.SameGraded P Q) (h2 : Desingularization.AbsorbingWords.SameGraded Q R) : Desingularization.AbsorbingWords.SameGraded P R := by
  intro f hf
  have hQ : ‖Q f‖ = ‖P f‖ := h1.norm_eq f
  have hQ0 : Q f ≠ 0 := by
    intro h0
    have : ‖P f‖ = 0 := by rw [← hQ, h0, norm_zero]
    have h3 := h1 f hf
    rw [this, h0, zero_sub, norm_neg] at h3
    exact absurd h3 (not_lt.2 (norm_nonneg _))
  have e : R f - P f = (R f - Q f) + (Q f - P f) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (h1 f hf))
  rw [← hQ]; exact h2 f (fun h0 => hQ0 (by rw [h0, map_zero]))

theorem preservesGroundClass_idLetter (γ : Subfield K) (hγ : IsFFiniteSubfield γ ∧ ∀ c ∈ γ, v c ≤ 1) (e : ℕ) :
    PreservesGroundClass (idLetter (k := k) (v := v) (F := F) γ hγ e) :=
  fun P _ _ _ => Desingularization.AbsorbingWords.SameGraded.refl P

theorem preservesGroundClass_compLetter [IsAlgClosed F] {a b n : ℕ} (ℓA : ParametrizedPointMap k v F a) (ℓB : ParametrizedPointMap k v F b)
    (hA : PreservesGroundClass ℓA) (hB : PreservesGroundClass ℓB) (hg : ℓB.gr = ℓA.gr) (σA : Fin a → Fin n) (σB : Fin b → Fin n) :
    PreservesGroundClass (compLetter ℓA ℓB hA hg σA σB) := by
  intro P s hP hs
  have h1 := hA P _ hP fun i => hs (σA i)
  exact sameGraded_trans h1 (hB _ _ (isIsometricPoint_of_sameGraded hP h1) fun i => hs (σB i))

theorem exists_letter_eq_foldr_and_inverse [IsAlgClosed F] (γ : Subfield K) (hγ : IsFFiniteSubfield γ ∧ ∀ c ∈ γ, v c ≤ 1) :
    ∀ (e : ℕ) (ℓ ℓi : Fin e → ParametrizedPointMap k v F 1), (∀ i, (ℓ i).gr = γ ∧ (ℓi i).gr = γ) →
    (∀ i, PreservesGroundClass (ℓ i) ∧ PreservesGroundClass (ℓi i) ∧ IsInverse (ℓ i) (ℓi i)) →
    ∃ Θ Θi : ParametrizedPointMap k v F e, PreservesGroundClass Θ ∧ PreservesGroundClass Θi ∧ IsInverse Θ Θi ∧ Θ.gr = γ ∧ Θi.gr = γ ∧ ∀ P s,
      Θ.act P s = (List.finRange e).foldr (fun i Q => (ℓ i).act Q ![s i]) P ∧
      Θi.act P s = (List.finRange e).foldl (fun Q i => (ℓi i).act Q ![s i]) P := by
  intro e
  induction e with
  | zero =>
    intro ℓ ℓi _ _
    exact ⟨idLetter γ hγ 0, idLetter γ hγ 0, preservesGroundClass_idLetter γ hγ 0, preservesGroundClass_idLetter γ hγ 0, fun P s _ _ => ⟨rfl, rfl⟩, rfl, rfl,
      fun P s => by simp [idLetter]⟩
  | succ e ih =>
    intro ℓ ℓi hgr hl
    obtain ⟨Θ', Θi', h1, h2, h3, hg1, hg2, h4⟩ := ih (fun i => ℓ i.succ) (fun i => ℓi i.succ)
      (fun i => hgr i.succ) (fun i => hl i.succ)
    have hv : ∀ (s : Fin (e+1) → F), (fun _ : Fin 1 => s 0) = ![s 0] := fun s => by
      ext i; fin_cases i; rfl
    refine ⟨compLetter Θ' (ℓ 0) h1 (by rw [(hgr 0).1, hg1]) Fin.succ (fun _ => 0),
      compLetter (ℓi 0) Θi' (hl 0).2.1 (by rw [hg2, (hgr 0).2]) (fun _ => 0) Fin.succ,
      preservesGroundClass_compLetter _ _ h1 (hl 0).1 _ _ _, preservesGroundClass_compLetter _ _ (hl 0).2.1 h2 _ _ _, ?_, hg1, (hgr 0).2, fun P s => ⟨?_, ?_⟩⟩
    · intro P s hP hs
      have hs1 : ∀ i : Fin 1, ‖(fun _ : Fin 1 => s 0) i‖ ≤ 1 := fun _ => hs 0
      have hst : ∀ i, ‖(fun i : Fin e => s i.succ) i‖ ≤ 1 := fun i => hs _
      constructor
      · show Θi'.act ((ℓi 0).act ((ℓ 0).act (Θ'.act P (fun i => s i.succ)) (fun _ => s 0))
          (fun _ => s 0)) (fun i => s i.succ) = P
        have hQ := isIsometricPoint_of_sameGraded hP (h1 P _ hP hst)
        rw [((hl 0).2.2 _ _ hQ hs1).1, (h3 P _ hP hst).1]
      · show (ℓ 0).act (Θ'.act (Θi'.act ((ℓi 0).act P (fun _ => s 0)) (fun i => s i.succ))
          (fun i => s i.succ)) (fun _ => s 0) = P
        have hQ := isIsometricPoint_of_sameGraded hP ((hl 0).2.1 P _ hP hs1)
        rw [(h3 _ _ hQ hst).2, ((hl 0).2.2 P _ hP hs1).2]
    · show (ℓ 0).act (Θ'.act P (fun i => s i.succ)) (fun _ => s 0) = _
      rw [(h4 P _).1, List.finRange_succ, List.foldr_cons, List.foldr_map, hv]
    · show Θi'.act ((ℓi 0).act P (fun _ => s 0)) (fun i => s i.succ) = _
      rw [(h4 _ _).2, List.finRange_succ, List.foldl_cons, List.foldl_map, hv]

theorem act_algEquiv_comp {e : ℕ} (ℓ : ParametrizedPointMap k v F e) (g : F ≃ₐ[k] F)
    (hg : ∀ z, ‖g z‖ = ‖z‖) (P : K →ₐ[k] F) (s : Fin e → F) (hP : IsIsometricPoint v P)
    (hs : ∀ i, ‖s i‖ ≤ 1) :
    ℓ.act ((g : F →ₐ[k] F).comp P) (fun i => g (s i)) = (g : F →ₐ[k] F).comp (ℓ.act P s) := by
  ext f
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨c, -, gf, hgf, hact⟩ := ℓ.hf f hf
  have hP' : IsIsometricPoint v ((g : F →ₐ[k] F).comp P) :=
    isIsometricPoint_of_norm_eq hP fun f => by simp [hg]
  have hs' : ∀ i, ‖g (s i)‖ ≤ 1 := fun i => by rw [hg]; exact hs i
  rw [hact _ _ hP' hs', AlgHom.comp_apply, AlgHom.comp_apply, hact P s hP hs]
  let σ : F →+* F := ((g : F →ₐ[k] F) : F →+* F)
  have hσ : ∀ z, ‖σ z‖ = ‖z‖ := fun z => hg z
  have hpt : Desingularization.HenselianFunctions.evalPoint (restrictPoint ((g : F →ₐ[k] F).comp P) v.integer) (fun i => g (s i)) =
      σ.comp (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) := by
    ext <;> simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint, σ]
  rw [hpt, IsPresentedFunction.comp_isometry hgf σ hσ _ (isAdmissible_evalPoint_restrictPoint hP hs), map_mul]
  rfl

theorem norm_act_sub_act_le {e : ℕ} (ℓ : ParametrizedPointMap k v F e) (θ : ℝ) (P Q : K →ₐ[k] F)
    (s s' : Fin e → F) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hP : IsIsometricPoint v P)
    (hQP : ∀ f, ‖Q f - P f‖ ≤ θ * ‖P f‖) (hs : ∀ i, ‖s i‖ ≤ 1) (hs' : ∀ i, ‖s' i - s i‖ ≤ θ)
    (f : K) : ‖ℓ.act Q s' f - ℓ.act P s f‖ ≤ θ * ‖P f‖ := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨c, -, gf, hgf, hact⟩ := ℓ.hf f hf
  have hQ : IsIsometricPoint v Q := isIsometricPoint_of_norm_eq hP fun f => Desingularization.AbsorbingWords.HahnSeriesApproximation.norm_eq_of_norm_sub_le_mul hθ1 (hQP f)
  have hs'b : ∀ i, ‖s' i‖ ≤ 1 := fun i => by
    have e : s' i = (s' i - s i) + s i := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hs' i).trans hθ1.le) (hs i))
  rw [hact Q s' hQ hs'b, hact P s hP hs]
  have hd : ∀ a, ‖Desingularization.HenselianFunctions.evalPoint (restrictPoint Q v.integer) s' a - Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s a‖ ≤ θ := fun a => by
    simp only [Desingularization.HenselianFunctions.evalPoint, coe_eval₂Hom]
    refine EvalNormBounds.norm_eval₂_sub_eval₂_le (restrictPoint P v.integer) (restrictPoint Q v.integer) (norm_restrictPoint_le_one hP) s s' hs hs'b (fun r => ?_) hs' a
    refine (hQP r).trans ?_
    exact mul_le_of_le_one_right hθ0 (norm_restrictPoint_le_one hP r)
  have hgl := norm_sub_le_of_isPresentedFunctionWithResidue hgf _ _ (isAdmissible_evalPoint_restrictPoint hP hs) (isAdmissible_evalPoint_restrictPoint hQ hs'b) hθ0 hθ1 hd
  have hb := (IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hgf _ (isAdmissible_evalPoint_restrictPoint hQ hs'b)).2
  have e : Q f * gf (Desingularization.HenselianFunctions.evalPoint (restrictPoint Q v.integer) s') - P f * gf (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) =
      (Q f - P f) * gf (Desingularization.HenselianFunctions.evalPoint (restrictPoint Q v.integer) s') +
        P f * (gf (Desingularization.HenselianFunctions.evalPoint (restrictPoint Q v.integer) s') - gf (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s)) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans (hQP f)
  · rw [norm_mul, mul_comm θ]; exact mul_le_mul_of_nonneg_left hgl (norm_nonneg _)

end Desingularization.LogResolution.AdditiveWords.LetterComposition

namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.AdditiveWords.LetterComposition
universe u

theorem lettersEquivariantLipschitzComposable : LettersEquivariantLipschitzComposable.{u} := by
  intro k K κ _ _ _ _ _ _ v
  haveI : CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete (Desingularization.AbsorbingWords.hahnSeriesSphericallyComplete κ)
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  refine ⟨fun e ℓ => ⟨fun g hg P s hP hs => act_algEquiv_comp ℓ g hg P s hP hs,
    fun θ P Q s s' h0 h1 hP hQ hs hs' f => norm_act_sub_act_le ℓ θ P Q s s' h0 h1 hP hQ hs hs' f⟩,
    fun γ hγ hv e ℓ ℓi hgr hl => ?_⟩
  obtain ⟨Θ, Θi, a, b, c, d1, d2, d⟩ := exists_letter_eq_foldr_and_inverse γ ⟨hγ, hv⟩ e ℓ ℓi hgr hl
  exact ⟨Θ, Θi, a, b, c, d1, d2, fun P s _ _ => d P s⟩

end Desingularization.LogResolution.AdditiveWords
