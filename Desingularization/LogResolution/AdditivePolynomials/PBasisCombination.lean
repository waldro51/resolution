import Desingularization.LogResolution.AdditivePolynomials.DerivationSystem

section CoordinateMonomialMembership

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

section
variable {R : Type u} [CommRing R] {j : ℕ} {𝔞 : AddSubgroup R} {t : Fin j → R} {D : Fin j → R →+ R}
  {p : ℕ} {ι : Type*}

lemma forall_mem_of_sum_mem_of_nonconstant_mem (h : IsDerivationSystem 𝔞 t D p) (S : Finset ι) (e : ι → Fin j → ℕ) (g : ι → R)
    (hinj : Set.InjOn e S) (hkey : ∀ I ∈ S, (∃ i, e I i ≠ 0) → g I ∈ 𝔞)
    (hsum : ∑ I ∈ S, coordMonomial t (e I) * g I ∈ 𝔞) : ∀ I ∈ S, g I ∈ 𝔞 := by
  classical
  intro I hI
  by_cases hz : ∃ i, e I i ≠ 0
  · exact hkey I hI hz
  have he0 : e I = 0 := funext fun i => by by_contra hc; exact hz ⟨i, hc⟩
  rw [← Finset.add_sum_erase S _ hI] at hsum
  have hrest : ∑ J ∈ S.erase I, coordMonomial t (e J) * g J ∈ 𝔞 := AddSubgroup.sum_mem _ fun J hJ => by
    have hJS := Finset.mem_of_mem_erase hJ
    have hne : e J ≠ e I := fun heq => Finset.ne_of_mem_erase hJ (hinj hJS hI heq)
    have : ∃ i, e J i ≠ 0 := by
      by_contra hc
      exact hne (by rw [he0]; exact funext fun i => by by_contra hc'; exact hc ⟨i, hc'⟩)
    exact h.coordMonomial_mul_mem _ (hkey J hJS this)
  have := 𝔞.sub_mem hsum hrest
  rwa [add_sub_cancel_right, he0, coordMonomial_zero, one_mul] at this

lemma nonconstant_mem_of_sum_coordMonomial_mul_mem_succ (h : IsDerivationSystem 𝔞 t D p) (m : ℕ)
    (IH : ∀ (S : Finset ι) (e : ι → Fin j → ℕ) (g : ι → R), Set.InjOn e S → (∀ I ∈ S, ∀ l, e I l < p) →
      (∀ I ∈ S, ∑ l, e I l ≤ m) → (∀ i, ∀ I ∈ S, D i (g I) ∈ 𝔞) →
      ∑ I ∈ S, coordMonomial t (e I) * g I ∈ 𝔞 → ∀ I ∈ S, g I ∈ 𝔞)
    (S : Finset ι) (e : ι → Fin j → ℕ) (g : ι → R) (hinj : Set.InjOn e S) (hp : ∀ I ∈ S, ∀ l, e I l < p)
    (hdeg : ∀ I ∈ S, ∑ l, e I l ≤ m + 1) (hg : ∀ i, ∀ I ∈ S, D i (g I) ∈ 𝔞)
    (hsum : ∑ I ∈ S, coordMonomial t (e I) * g I ∈ 𝔞) : ∀ I ∈ S, (∃ i, e I i ≠ 0) → g I ∈ 𝔞 := by
  classical
  rintro I₀ hI₀ ⟨i, hi⟩
  set S' := S.filter (fun I => e I i ≠ 0) with hS'
  set e' : ι → Fin j → ℕ := fun I => Function.update (e I) i (e I i - 1) with he'
  set g' : ι → R := fun I => ((e I i : ℕ) : R) * g I with hg'
  have hD : D i (∑ I ∈ S, coordMonomial t (e I) * g I) =
      ∑ I ∈ S, coordMonomial t (e I) * D i (g I) + ∑ I ∈ S', coordMonomial t (e' I) * g' I := by
    rw [map_sum, hS', Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [h.leib, h.map_coordMonomial]
    split_ifs with hne
    · simp only [hg', he']; ring
    · have hne' : e I i = 0 := by by_contra hc; exact hne hc
      rw [hne']; simp
  have h1 : ∑ I ∈ S, coordMonomial t (e I) * D i (g I) ∈ 𝔞 :=
    AddSubgroup.sum_mem _ fun I hI => h.coordMonomial_mul_mem _ (hg i I hI)
  have h2 : ∑ I ∈ S', coordMonomial t (e' I) * g' I ∈ 𝔞 := by
    have := 𝔞.sub_mem (h.da i _ hsum) h1
    rwa [hD, add_sub_cancel_left] at this
  have hI₀' : I₀ ∈ S' := Finset.mem_filter.2 ⟨hI₀, hi⟩
  have key := IH S' e' g' ?_ ?_ ?_ ?_ h2 I₀ hI₀'
  · exact h.nn (e I₀ i) (Nat.pos_of_ne_zero hi) (hp I₀ hI₀ i) _ key
  · intro I hI J hJ heq
    have hI' := Finset.mem_filter.1 hI
    have hJ' := Finset.mem_filter.1 hJ
    apply hinj hI'.1 hJ'.1
    funext l
    have := congrFun heq l
    by_cases hl : l = i
    · subst hl
      simp only [he', Function.update_self] at this
      have := hI'.2; have := hJ'.2; omega
    · simpa only [he', Function.update_of_ne hl] using this
  · intro I hI l
    have := hp I (Finset.mem_filter.1 hI).1 l
    simp only [he']
    by_cases hl : l = i
    · subst hl; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hl]; exact this
  · intro I hI
    have hIS := Finset.mem_filter.1 hI
    have hs := hdeg I hIS.1
    simp only [he']
    rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs
    have : Finset.univ \ {i} = Finset.univ.erase i := by
      ext x; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
    rw [this]
    have := hIS.2
    omega
  · intro l I hI
    simp only [hg']
    rw [h.leib, h.map_natCast, mul_zero, add_zero, ← nsmul_eq_mul]
    exact AddSubgroup.nsmul_mem _ (hg l I (Finset.mem_filter.1 hI).1) _

theorem forall_mem_of_sum_coordMonomial_mul_mem (h : IsDerivationSystem 𝔞 t D p) (m : ℕ) : ∀ (S : Finset ι) (e : ι → Fin j → ℕ) (g : ι → R),
    Set.InjOn e S → (∀ I ∈ S, ∀ l, e I l < p) → (∀ I ∈ S, ∑ l, e I l ≤ m) →
    (∀ i, ∀ I ∈ S, D i (g I) ∈ 𝔞) → ∑ I ∈ S, coordMonomial t (e I) * g I ∈ 𝔞 → ∀ I ∈ S, g I ∈ 𝔞 := by
  induction m with
  | zero =>
    intro S e g hinj _ hdeg _ hsum
    refine forall_mem_of_sum_mem_of_nonconstant_mem h S e g hinj (fun I hI ⟨i, hi⟩ => absurd ?_ hi) hsum
    have := hdeg I hI
    have := Finset.single_le_sum (f := e I) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  | succ m ih =>
    intro S e g hinj hp hdeg hg hsum
    exact forall_mem_of_sum_mem_of_nonconstant_mem h S e g hinj (nonconstant_mem_of_sum_coordMonomial_mul_mem_succ h m ih S e g hinj hp hdeg hg hsum) hsum

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

end CoordinateMonomialMembership

section PBasisCombination

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {F : Type u} [Field F] {p : ℕ} [hp : Fact p.Prime] [CharP F p] {j : ℕ}

abbrev pthPowerSubfield (F : Type u) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] : Subfield F :=
  (frobenius F p).fieldRange

lemma mem_pthPowerSubfield {y : F} : y ∈ pthPowerSubfield F p ↔ ∃ a : F, a ^ p = y := by
  simp [RingHom.mem_fieldRange, frobenius_def]

def reducedMonomial (x : Fin j → F) (I : Fin j → Fin p) : F := ∏ m, x m ^ (I m : ℕ)

noncomputable def pBasisCombination (x : Fin j → F) : ((Fin j → Fin p) → pthPowerSubfield F p) →ₗ[pthPowerSubfield F p] F where
  toFun z := ∑ I, (z I : F) * reducedMonomial x I
  map_add' z w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c z := by
    simp only [Pi.smul_apply, smul_eq_mul, Subfield.coe_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Subfield.smul_def, smul_eq_mul]; ring

lemma pBasisCombination_apply (x : Fin j → F) (z : (Fin j → Fin p) → pthPowerSubfield F p) :
    pBasisCombination x z = ∑ I, (z I : F) * reducedMonomial x I := rfl

lemma pBasisCombination_injective (x : Fin j → F)
    (hind : ∀ c : (Fin j → Fin p) → F, ∑ I, reducedMonomial x I * c I ^ p = 0 → c = 0) :
    Function.Injective (pBasisCombination (p := p) x) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  choose a ha using fun I => mem_pthPowerSubfield.1 (z I).2
  have h0 : a = 0 := hind a (by
    rw [pBasisCombination_apply] at hz
    rw [← hz]; exact Finset.sum_congr rfl fun I _ => by rw [ha, mul_comm])
  funext I
  apply Subtype.ext
  rw [← ha I, h0]
  simp [hp.out.ne_zero]

lemma pBasisCombination_surjective (x : Fin j → F) (hx : WoundFrames.IsPBasis p x) : Function.Surjective (pBasisCombination (p := p) x) := by
  intro y
  obtain ⟨a, ha, -⟩ := hx y
  refine ⟨fun I => ⟨a I ^ p, mem_pthPowerSubfield.2 ⟨a I, rfl⟩⟩, ?_⟩
  rw [pBasisCombination_apply, ha]
  exact Finset.sum_congr rfl fun I _ => by rw [mul_comm]; rfl

lemma eq_zero_of_sum_reducedMonomial_mul_pow_eq_zero (x : Fin j → F) (hx : WoundFrames.IsPBasis p x) :
    ∀ c : (Fin j → Fin p) → F, ∑ I, reducedMonomial x I * c I ^ p = 0 → c = 0 := by
  intro c hc
  obtain ⟨a, -, hu⟩ := hx 0
  have h1 := hu c (by rw [← hc]; rfl)
  have h2 := hu 0 (by simp [hp.out.ne_zero])
  rw [h1, h2]

theorem isPBasis_of_reducedMonomial_independent (x s : Fin j → F) (hx : WoundFrames.IsPBasis p x)
    (hs : ∀ c : (Fin j → Fin p) → F, ∑ I, reducedMonomial s I * c I ^ p = 0 → c = 0) : WoundFrames.IsPBasis p s := by
  let ex := LinearEquiv.ofBijective (pBasisCombination (p := p) x) ⟨pBasisCombination_injective x (eq_zero_of_sum_reducedMonomial_mul_pow_eq_zero x hx), pBasisCombination_surjective x hx⟩
  let f := ex.symm.toLinearMap ∘ₗ pBasisCombination (p := p) s
  have hf : Function.Injective f := ex.symm.injective.comp (pBasisCombination_injective s hs)
  have hfs : Function.Surjective f := LinearMap.injective_iff_surjective.1 hf
  intro y
  obtain ⟨z, hz⟩ := hfs (ex.symm y)
  have hz' : pBasisCombination (p := p) s z = y := by
    have := congrArg ex hz
    simpa [f] using this
  choose a ha using fun I => mem_pthPowerSubfield.1 (z I).2
  refine ⟨a, ?_, ?_⟩
  · rw [← hz', pBasisCombination_apply]
    exact Finset.sum_congr rfl fun I _ => by rw [ha, mul_comm]; rfl
  · intro b hb
    have hab : ∑ I, reducedMonomial s I * (b I - a I) ^ p = 0 := by
      simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
      have e1 : ∑ I, reducedMonomial s I * b I ^ p = y := by rw [hb]; rfl
      have e2 : ∑ I, reducedMonomial s I * a I ^ p = y := by
        rw [← hz', pBasisCombination_apply]
        exact Finset.sum_congr rfl fun I _ => by rw [ha, mul_comm]
      rw [e1, e2, sub_self]
    have := hs _ hab
    funext I
    exact sub_eq_zero.1 (congrFun this I)

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

end PBasisCombination
