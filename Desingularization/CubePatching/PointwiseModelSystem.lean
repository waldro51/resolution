module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

section UniformizationGerms

namespace Desingularization.Patching
open Set

universe u
structure UniformizationData where
  L : ℕ → Type u
  top : ∀ i, TopologicalSpace (L i)
  cpt : ∀ i, @CompactSpace (L i) (top i)
  t2 : ∀ i, @T2Space (L i) (top i)
  pr : ∀ i, L (i+1) → L i
  pr_cont : ∀ i, @Continuous _ _ (top (i+1)) (top i) (pr i)
  LogFunctionIndex : ℕ → Type u
  lg : ∀ {i}, LogFunctionIndex i → L i → ℝ
  lg_cont : ∀ {i} (J : LogFunctionIndex i), @Continuous _ _ (top i) _ (lg J)
  lg_nonpos : ∀ {i} (J : LogFunctionIndex i) w, lg J w ≤ 0
  one : ∀ i, LogFunctionIndex i
  pi : ∀ i, LogFunctionIndex i
  mul : ∀ {i}, LogFunctionIndex i → LogFunctionIndex i → LogFunctionIndex i
  sup : ∀ {i}, LogFunctionIndex i → LogFunctionIndex i → LogFunctionIndex i
  pow : ∀ {i}, LogFunctionIndex i → {q : ℚ // 0 < q} → LogFunctionIndex i
  mu : ∀ i, LogFunctionIndex (i+1)
  pull : ∀ {i}, LogFunctionIndex i → LogFunctionIndex (i+1)
  lg_one : ∀ i w, lg (one i) w = 0
  lg_pi : ∀ i w, lg (pi i) w = -1
  lg_mul : ∀ {i} (a b : LogFunctionIndex i) w, lg (mul a b) w = lg a w + lg b w
  lg_sup : ∀ {i} (a b : LogFunctionIndex i) w, lg (sup a b) w = max (lg a w) (lg b w)
  lg_pow : ∀ {i} (a : LogFunctionIndex i) q w, lg (pow a q) w = (q.1 : ℝ) * lg a w
  lg_pull : ∀ {i} (a : LogFunctionIndex i) w, lg (pull a) w = lg a (pr i w)
  Str : ℕ → Type u
  str_ne : ∀ i, Nonempty (Str i)
  idl : ∀ {i}, Str i → LogFunctionIndex i
  See : ∀ {i}, Str i → LogFunctionIndex i → Set (L i)
  see_open : ∀ {i} (s : Str i) J, @IsOpen _ (top i) (See s J)
  see_sub : ∀ {i} (s : Str i) J, See s J ⊆ See s (one i)
  see_idl : ∀ {i} (s : Str i), See s (one i) ⊆ See s (idl s)
  see_pi : ∀ {i} (s : Str i), See s (one i) ⊆ See s (pi i)
  see_mu : ∀ {i} (s : Str (i+1)), See s (one (i+1)) ⊆ See s (mu i)
  crd : ∀ i, Fin i → LogFunctionIndex i
  crd_last : ∀ i, crd (i+1) (Fin.last i) = mu i
  crd_cast : ∀ i (l : Fin i), crd (i+1) l.castSucc = pull (crd i l)
  see_crd : ∀ {i} (s : Str i) l, See s (one i) ⊆ See s (crd i l)
  see_trans : ∀ {i} (t s : Str i) J, See t (idl s) ∩ See s J ⊆ See t J
  see_mul : ∀ {i} (s : Str i) a b, See s (mul a b) = See s a ∩ See s b
  see_sup : ∀ {i} (s : Str i) a b, See s a ∩ See s b ⊆ See s (sup a b)
  see_pow : ∀ {i} (s : Str i) a q, See s (pow a q) = See s a
  see_loc : ∀ {i} (s : Str i) (a b J J' : LogFunctionIndex i) (x y : ℝ) w, w ∈ See s a → w ∈ See s b →
    x < lg a w - lg b w → lg a w - lg b w < y →
    (∀ w', x < lg a w' - lg b w' → lg a w' - lg b w' < y → lg J w' = lg J' w') → w ∈ See s J → w ∈ See s J'
  up : ∀ {i}, Str i → Str (i+1)
  idl_up : ∀ {i} (s : Str i), idl (up s) = pull (idl s)
  see_up : ∀ {i} (s : Str i) J, pr i ⁻¹' See s J ⊆ See (up s) (pull J)
  Princ : Str 0 → LogFunctionIndex 0 → LogFunctionIndex 0 → ℚ → Prop
  Ext : Str 0 → Str 0 → LogFunctionIndex 0 → LogFunctionIndex 0 → ℚ → Prop

namespace UniformizationData
variable (G : UniformizationData)
instance instTopologicalSpaceL (i : ℕ) : TopologicalSpace (G.L i) := G.top i
instance instCompactSpaceL (i : ℕ) : CompactSpace (G.L i) := G.cpt i
instance instT2SpaceL (i : ℕ) : T2Space (G.L i) := G.t2 i

structure QFunction (i : ℕ) where
  num : G.LogFunctionIndex i
  den : G.LogFunctionIndex i
variable {G}
def levelClass {i} (w : G.L i) : Set (G.L i) := {w' | ∀ J : G.LogFunctionIndex i, G.lg J w' = G.lg J w}
def IsSaturated {i} (K : Set (G.L i)) : Prop := IsCompact K ∧ ∀ w ∈ K, levelClass w ⊆ K
def pullbackFromZero : (i : ℕ) → G.LogFunctionIndex 0 → G.LogFunctionIndex i
  | 0, J => J
  | i+1, J => G.pull (pullbackFromZero i J)
structure LogBox where
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  h : ∀ l, -1 < lo l ∧ lo l < hi l ∧ hi l < 0
def cube (K : Set (G.L 0)) (B : LogBox) : (i : ℕ) → Set (G.L i)
  | 0 => K
  | i+1 => {w | G.pr i w ∈ cube K B i ∧ B.lo i ≤ G.lg (G.mu i) w ∧ G.lg (G.mu i) w ≤ B.hi i}
def cubeBoundary (K : Set (G.L 0)) (B : LogBox) : (i : ℕ) → Set (G.L i)
  | 0 => ∅
  | i+1 => {w ∈ cube K B (i+1) | G.pr i w ∈ cubeBoundary K B i ∨ G.lg (G.mu i) w = B.lo i ∨ G.lg (G.mu i) w = B.hi i}
variable (G)
variable {G}
variable (G)
end UniformizationData
end Desingularization.Patching

end UniformizationGerms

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
