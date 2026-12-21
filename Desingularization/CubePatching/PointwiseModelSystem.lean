module

public import Desingularization.CubePatching.UniformizationGerms

@[expose] public section

namespace Desingularization.Patching
open Set

abbrev Variable := ℕ ⊕ (ℕ × ℕ)
def logRadiusBound : Variable → ℝ
  | .inl _ => 1
  | .inr p => (p.2 : ℝ) + 1
def cubeVariables : ℕ → Finset Variable
  | 0 => ∅
  | i+1 => insert (Sum.inl i) (cubeVariables i)

universe u
structure PointwiseModelSystem where
  L : Finset Variable → Type u
  top : ∀ S, TopologicalSpace (L S)
  cpt : ∀ S, @CompactSpace (L S) (top S)
  t2 : ∀ S, @T2Space (L S) (top S)
  pr : ∀ {S T : Finset Variable}, S ⊆ T → L T → L S
  pr_cont : ∀ {S T : Finset Variable} (h : S ⊆ T), @Continuous _ _ (top T) (top S) (pr h)
  pr_refl : ∀ {S : Finset Variable} (h : S ⊆ S) z, pr h z = z
  pr_pr : ∀ {R S T : Finset Variable} (h : R ⊆ S) (h' : S ⊆ T) z, pr h (pr h' z) = pr (h.trans h') z
  LogFunctionIndex : Finset Variable → Type u
  lg : ∀ {S : Finset Variable}, LogFunctionIndex S → L S → ℝ
  lg_cont : ∀ {S : Finset Variable} (J : LogFunctionIndex S), @Continuous _ _ (top S) _ (lg J)
  lg_nonpos : ∀ {S : Finset Variable} (J : LogFunctionIndex S) w, lg J w ≤ 0
  one : ∀ S, LogFunctionIndex S
  pi : ∀ S, LogFunctionIndex S
  mul : ∀ {S : Finset Variable}, LogFunctionIndex S → LogFunctionIndex S → LogFunctionIndex S
  sup : ∀ {S : Finset Variable}, LogFunctionIndex S → LogFunctionIndex S → LogFunctionIndex S
  pow : ∀ {S : Finset Variable}, LogFunctionIndex S → {q : ℚ // 0 < q} → LogFunctionIndex S
  mu : ∀ {S : Finset Variable} (v : Variable), v ∈ S → LogFunctionIndex S
  pull : ∀ {S T : Finset Variable}, S ⊆ T → LogFunctionIndex S → LogFunctionIndex T
  lg_one : ∀ S w, lg (one S) w = 0
  lg_pi : ∀ S w, lg (pi S) w = -1
  lg_mul : ∀ {S : Finset Variable} (a b : LogFunctionIndex S) w, lg (mul a b) w = lg a w + lg b w
  lg_sup : ∀ {S : Finset Variable} (a b : LogFunctionIndex S) w, lg (sup a b) w = max (lg a w) (lg b w)
  lg_pow : ∀ {S : Finset Variable} (a : LogFunctionIndex S) q w, lg (pow a q) w = (q.1 : ℝ) * lg a w
  lg_pull : ∀ {S T : Finset Variable} (h : S ⊆ T) (a : LogFunctionIndex S) w, lg (pull h a) w = lg a (pr h w)
  lg_mu : ∀ {S T : Finset Variable} (h : S ⊆ T) v (hv : v ∈ S) w, lg (mu v (h hv)) w = lg (mu v hv) (pr h w)
  Mod : Finset Variable → Type u
  mod_ne : ∀ S, Nonempty (Mod S)
  idl : ∀ {S : Finset Variable}, Mod S → LogFunctionIndex S
  PS : ∀ {S : Finset Variable}, Mod S → LogFunctionIndex S → Set (L S)
  ps_sub : ∀ {S : Finset Variable} (s : Mod S) J, PS s J ⊆ PS s (one S)
  ps_idl : ∀ {S : Finset Variable} (s : Mod S), PS s (one S) ⊆ PS s (idl s)
  ps_pi : ∀ {S : Finset Variable} (s : Mod S), PS s (one S) ⊆ PS s (pi S)
  ps_mu : ∀ {S : Finset Variable} (s : Mod S) v (hv : v ∈ S), PS s (one S) ⊆ PS s (mu v hv)
  ps_trans : ∀ {S : Finset Variable} (t s : Mod S) J, PS t (idl s) ∩ PS s J ⊆ PS t J
  ps_mul : ∀ {S : Finset Variable} (s : Mod S) a b, PS s (mul a b) = PS s a ∩ PS s b
  ps_sup : ∀ {S : Finset Variable} (s : Mod S) a b, PS s a ∩ PS s b ⊆ PS s (sup a b)
  ps_pow : ∀ {S : Finset Variable} (s : Mod S) a q, PS s (pow a q) = PS s a
  ps_loc : ∀ {S : Finset Variable} (s : Mod S) (a b J J' : LogFunctionIndex S) w, w ∈ PS s a → w ∈ PS s b →
    (∀ w', lg a w' - lg b w' = lg a w - lg b w → lg J w' = lg J' w') → w ∈ PS s J → w ∈ PS s J'
  up : ∀ {S T : Finset Variable}, S ⊆ T → Mod S → Mod T
  idl_up : ∀ {S T : Finset Variable} (h : S ⊆ T) (s : Mod S), idl (up h s) = pull h (idl s)
  ps_up : ∀ {S T : Finset Variable} (h : S ⊆ T) (s : Mod S) J, pr h ⁻¹' PS s J ⊆ PS (up h s) (pull h J)
  Princ : Mod ∅ → LogFunctionIndex ∅ → LogFunctionIndex ∅ → ℚ → Prop
  Ext : Mod ∅ → Mod ∅ → LogFunctionIndex ∅ → LogFunctionIndex ∅ → ℚ → Prop
  Rho : ∀ {S : Finset Variable}, Mod S → Mod S → L S → Prop

namespace PointwiseModelSystem
variable (G : PointwiseModelSystem)
instance instTopologicalSpaceL (S : Finset Variable) : TopologicalSpace (G.L S) := G.top S
instance instCompactSpaceL (S : Finset Variable) : CompactSpace (G.L S) := G.cpt S
instance instT2SpaceL (S : Finset Variable) : T2Space (G.L S) := G.t2 S
variable {G}
def base {S : Finset Variable} (z : G.L S) : G.L ∅ := G.pr (Finset.empty_subset S) z
variable (G)
end PointwiseModelSystem
end Desingularization.Patching
