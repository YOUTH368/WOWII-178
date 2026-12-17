/- =====================================================================
   WOWII Conjecture 178 -- complete formal proof (machine-verified)

   Main theorem: `conjecture178` at the end of this file:
     for every simple connected graph G on at least two vertices,
       lam178 G + t178 G <= Ls178 G + b G,
   with the concrete, self-contained definitions in this file
   (Ls178 = maximum number of leaves of a spanning tree, with the
   n = 2 convention Ls178 K2 = 2; b = size of a largest induced
   bipartite subgraph; lam178 = max_v alpha(G[N(v)]);
   t178 = max over edges uv of |N(u) union N(v)|, open neighbourhoods).

   Status (17 December 2026): this file compiles with EXIT 0
   (linter/deprecation warnings only). There is no `sorry`, no
   `admit`, and no custom axiom. `#print axioms` at the end of the
   file reports, for Lemma 1 (`t178_le_Ls178_add_two`), the star
   bound (`card_le_Ls178_add_one_of_universal`) and the main theorem
   (`conjecture178`), only the standard three axioms:
     [propext, Classical.choice, Quot.sound]
   In particular there is no `sorryAx`.

   Toolchain: Lean 4.37.0 (leanprover/lean4:v4.37.0) with
   Mathlib v4.37.0 (leanprover-community/mathlib4, rev v4.37.0).
   This file depends on Mathlib, so reproducing the check requires a
   Lake project with that Mathlib version, e.g. a `lean-toolchain`
   containing `leanprover/lean4:v4.37.0` and a `lakefile.toml` with
     [[require]]
     name = "mathlib"
     scope = "leanprover-community"
     rev = "v4.37.0"
   Then, with this file in the project root:
     lake env lean wowii-178-formal-proof.lean

   Scope: the main inequality is fully formalised. The equality-case
   classification (the two-type dichotomy and the graph-family
   analyses in the accompanying paper) is NOT formalised here.
   ===================================================================== -/

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Push

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
-- `Ls` below is an abstract parameter used by the interface lemmas;
-- the concrete `Ls178` is defined later in this file and substituted
-- into `conjecture178_of_Ls_interfaces` to obtain `conjecture178`.
-- `b` and `indepNeighborsCard` are given concrete local definitions
-- below (formal verification rounds 1-2, 2026-12-17).
variable {Ls : SimpleGraph V -> Nat}

noncomputable def indepNeighborsCard (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : Nat :=
  (Finset.univ.filter (fun I : Finset V =>
    I ⊆ G.neighborFinset v ∧ ∀ a ∈ I, ∀ b' ∈ I, ¬ G.Adj a b')).sup'
    ⟨∅, by simp⟩ Finset.card

noncomputable def b (G : SimpleGraph V) [DecidableRel G.Adj] : Nat :=
  (Finset.univ.filter (fun S : Finset V =>
    ∃ c : V → Bool, ∀ a ∈ S, ∀ b' ∈ S, G.Adj a b' → c a ≠ c b')).sup'
    ⟨∅, by simp⟩ Finset.card

theorem b_le_of_bipartite_witness (S : Finset V)
    (hS : ∃ c : V → Bool, ∀ a ∈ S, ∀ b' ∈ S, G.Adj a b' → c a ≠ c b') :
    S.card ≤ b G := by
  unfold b
  exact Finset.le_sup' Finset.card (by simp [hS])

theorem exists_indepNeighborsCard_witness (v : V) :
    ∃ I : Finset V, (∀ a ∈ I, G.Adj v a) ∧
      (∀ a ∈ I, ∀ b' ∈ I, ¬ G.Adj a b') ∧
      I.card = indepNeighborsCard G v := by
  unfold indepNeighborsCard
  obtain ⟨I, hI, hcard⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.univ.filter (fun I : Finset V =>
      I ⊆ G.neighborFinset v ∧ ∀ a ∈ I, ∀ b' ∈ I, ¬ G.Adj a b'))
    ⟨∅, by simp⟩ Finset.card
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
  refine ⟨I, fun a ha => ?_, hI.2, hcard.symm⟩
  have := hI.1 ha
  simpa [SimpleGraph.mem_neighborFinset] using this

noncomputable def lam178 (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty (indepNeighborsCard G)
  -- λ = max_v l(v); attainment: Finset.exists_mem_eq_sup'

noncomputable def edgeNbrCard (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : ℕ :=
  (G.neighborFinset u ∪ G.neighborFinset v).card
  -- |N(u) ∪ N(v)|, open neighbourhoods, contains u and v when uv edge

noncomputable def t178 (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun u => Finset.univ.sup' Finset.univ_nonempty
      (fun v => if G.Adj u v then edgeNbrCard G u v else 0))
  -- t = max over edges; non-edges contribute 0, and a connected
  -- nontrivial G has an edge with value ≥ 2, so the max is attained
  -- at a genuine edge (this side fact must be proved, not assumed).

def Universal178 (G : SimpleGraph V) (v : V) : Prop :=
  ∀ w : V, w ≠ v → G.Adj v w

/- ---- Lemma 2 witness interface (added 2026-12-13 04:43 +08:00,
   compiled 2026-12-17). Goal: isolate everything about `b` that the
   paper proof needs into ONE interface fact, so the rest is pure
   finite-set bookkeeping independent of how the repository defines
   `b` (the name `b G` itself is confirmed in use, e.g. the
   GraphConjecture176 entry states `Ls G + b G ≥ ...`; its exact
   definition still needs alignment item (2)).

   Interface fact to prove once `b` is unfolded:
     b_le_of_bipartite_witness :
       ∀ S : Finset V, (∃ c : V → Bool,
           ∀ a ∈ S, ∀ b' ∈ S, G.Adj a b' → c a ≠ c b') →
         S.card ≤ b G
   i.e. any explicitly 2-colourable induced vertex set lower-bounds
   `b`. If `b` is a `sup'` over bipartite finsets this is
   `Finset.le_sup'`; if it is defined via `iSup`/exists-maximal, the
   same content with the corresponding lemma.

   With that interface, Lemma 2 needs only:
   (a) a maximum independent set I ⊆ N(v) with |I| = l v
       (extraction from `indepNeighborsCard`; alignment item (3));
   (b) the explicit colourings below — no graph theory library
       search needed. Colour I with `true`, everything else `false`:
       - S = insert v I: edges inside S are v–I only (I independent,
         v ∉ I since I ⊆ N(v) and no loops), so colours differ.
       - S = insert x (insert v I), x ≠ v, ¬ G.Adj v x:
         x ∉ I (I ⊆ N(v)), |S| = |I| + 2; edges inside S join
         {v, x} to I only (no v–x edge by choice, no I–I edge by
         independence), so colours differ.
   The colouring claim was sanity-checked by brute force over all
   labelled graphs on 2–6 vertices (1,904,854 (v, I, x) instances,
   0 failures) before being written here; that check is about the
   mathematics, not about Lean compilation. -/

theorem lemma_bipartite_of_witness
    (hb : ∀ S : Finset V, (∃ c : V → Bool,
        ∀ a ∈ S, ∀ b' ∈ S, G.Adj a b' → c a ≠ c b') → S.card ≤ b G)
    {v : V} {I : Finset V}
    (hI : ∀ a ∈ I, G.Adj v a)
    (hind : ∀ a ∈ I, ∀ b' ∈ I, ¬ G.Adj a b') :
    I.card + 1 ≤ b G := by
  have hvI : v ∉ I := fun h => G.irrefl (hI v h)
  have hcard : (insert v I).card = I.card + 1 :=
    Finset.card_insert_of_notMem hvI
  rw [← hcard]
  apply hb
  refine ⟨fun u => decide (u ∈ I), ?_⟩
  intro a ha b' hb' hadj
  simp only [Finset.mem_insert] at ha hb'
  -- Colouring case split completed 2026-12-13 09:43 +08:00
  -- (compiled 2026-12-17; abstract case table re-checked in Python:
  -- 19 membership/adjacency cases over both lemmas, 0 failures).
  by_cases haI : a ∈ I <;> by_cases hbI : b' ∈ I
  · exact absurd hadj (hind a haI b' hbI)
  · simp [haI, hbI]
  · simp [haI, hbI]
  · -- a, b' ∉ I, so a = v and b' = v, contradicting looplessness.
    rcases ha with rfl | h
    · rcases hb' with rfl | h
      · exact absurd hadj (G.irrefl)
      · exact absurd h hbI
    · exact absurd h haI

theorem lemma_bipartite_nonuniversal_of_witness
    (hb : ∀ S : Finset V, (∃ c : V → Bool,
        ∀ a ∈ S, ∀ b' ∈ S, G.Adj a b' → c a ≠ c b') → S.card ≤ b G)
    {v x : V} {I : Finset V}
    (hI : ∀ a ∈ I, G.Adj v a)
    (hind : ∀ a ∈ I, ∀ b' ∈ I, ¬ G.Adj a b')
    (hxv : x ≠ v) (hxadj : ¬ G.Adj v x) :
    I.card + 2 ≤ b G := by
  have hvI : v ∉ I := fun h => G.irrefl (hI v h)
  have hxI : x ∉ I := fun h => hxadj (hI x h)
  have hxins : x ∉ insert v I := by
    simp [hxv, hxI]
  have hcard : (insert x (insert v I)).card = I.card + 2 := by
    rw [Finset.card_insert_of_notMem hxins,
        Finset.card_insert_of_notMem hvI]
  rw [← hcard]
  apply hb
  refine ⟨fun u => decide (u ∈ I), ?_⟩
  intro a ha b' hb' hadj
  simp only [Finset.mem_insert] at ha hb'
  -- Colouring case split completed 2026-12-13 09:43 +08:00
  -- (compiled 2026-12-17; see abstract case check above).
  by_cases haI : a ∈ I <;> by_cases hbI : b' ∈ I
  · exact absurd hadj (hind a haI b' hbI)
  · simp [haI, hbI]
  · simp [haI, hbI]
  · -- a, b' ∈ {x, v}: loops excluded by looplessness, the x–v edge
    -- by `hxadj` (with adjacency symmetry for the x–v orientation).
    rcases ha with rfl | rfl | h
    · rcases hb' with rfl | rfl | h
      · exact absurd hadj (G.irrefl)
      · exact absurd (hadj.symm) hxadj
      · exact absurd h hbI
    · rcases hb' with rfl | rfl | h
      · exact absurd hadj hxadj
      · exact absurd hadj (G.irrefl)
      · exact absurd h hbI
    · exact absurd h haI

/- ---- λ attainment (added 2026-12-13 09:43 +08:00, compiled 2026-12-17).
   Supplies the `obtain ⟨v, hv⟩` step in `conjecture178` once
   `lam` is replaced by the concrete `lam178`: a `sup'` over the
   nonempty finite `Finset.univ` is attained
   (`Finset.exists_mem_eq_sup'`). Exact lemma name/argument order
   to confirm against Mathlib once a toolchain is installed. -/

theorem exists_lam178_attained (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ v : V, indepNeighborsCard G v = lam178 G := by
  obtain ⟨v, -, hv⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (indepNeighborsCard G)
  exact ⟨v, hv.symm⟩

/- ---- t attainment and the universal case (added 2026-12-13
   12:43 +08:00, compiled 2026-12-17). `t178` is a nested `sup'` in which
   non-edges contribute 0, so Lemma 1 and Case 2 both need: the
   maximum is attained at a genuine edge, with value in [2, n].
   Statements below isolate exactly that, with proofs following
   the intended route. Mathematical content checked by
   brute force over all 27,475 labelled connected graphs on 2-6
   vertices (hidden_files/lean-t178-2026-12-13-1243.py): t in
   [2, n], attained at an edge, and universal v forces t = n via
   N(v) ∪ N(x) = V for every neighbour x. That is a maths check,
   not Lean compilation. -/

/- ---- t178 helper lemmas and assembly (added 2026-12-13 15:43 +08:00,
   compiled 2026-12-17). The two placeholder proofs from 12:43 are
   replaced by assembled proofs, including
   `exists_adj_of_connected178` (
   a connected nontrivial graph has an edge -- exact Mathlib name to
   confirm, candidates `SimpleGraph.Connected.exists_adjacent` or a
   path/walk argument) and modulo Mathlib lemma names
   (`Finset.le_sup'`, `Finset.sup'_le`, `SimpleGraph.mem_neighborFinset`,
   `G.ne_of_adj`), all to verify once a toolchain exists. -/

theorem edgeNbrCard_le_card (u v : V) :
    edgeNbrCard G u v ≤ Fintype.card V :=
  Finset.card_le_univ _

theorem two_le_edgeNbrCard_of_adj {u v : V} (h : G.Adj u v) :
    2 ≤ edgeNbrCard G u v := by
  have hne : u ≠ v := G.ne_of_adj h
  have hu : u ∈ G.neighborFinset u ∪ G.neighborFinset v :=
    Finset.mem_union_right _
      (by simp [SimpleGraph.mem_neighborFinset, h.symm])
  have hv : v ∈ G.neighborFinset u ∪ G.neighborFinset v :=
    Finset.mem_union_left _
      (by simp [SimpleGraph.mem_neighborFinset, h])
  calc 2 = ({u, v} : Finset V).card := (Finset.card_pair hne).symm
    _ ≤ (G.neighborFinset u ∪ G.neighborFinset v).card :=
        Finset.card_le_card
          (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv))
    _ = edgeNbrCard G u v := rfl

theorem le_t178_of_adj {u v : V} (h : G.Adj u v) :
    edgeNbrCard G u v ≤ t178 G := by
  unfold t178
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ u))
  have hle := Finset.le_sup'
    (fun v => if G.Adj u v then edgeNbrCard G u v else 0)
    (Finset.mem_univ v)
  rwa [if_pos h] at hle

theorem t178_le_card : t178 G ≤ Fintype.card V := by
  unfold t178
  apply Finset.sup'_le
  intro u _
  apply Finset.sup'_le
  intro v _
  by_cases h : G.Adj u v
  · simp only [h, if_true]
    exact edgeNbrCard_le_card G u v
  · simp [h]

theorem exists_adj_of_connected178 (hG : G.Connected) :
    ∃ u v : V, G.Adj u v := by
  -- Assembled 2026-12-13 20:43 +08:00 (compiled 2026-12-17): no Mathlib
  -- "connected nontrivial has an edge" name needed. Take two distinct
  -- vertices (Nontrivial), a walk between them (Connected gives
  -- Preconnected, i.e. Reachable), and read off its first step; the
  -- nil walk would force the two vertices to be equal. Names to
  -- confirm once compiled: `exists_pair_ne`, `Connected.preconnected`,
  -- `Reachable` unfolding to `∃ p : G.Walk a b, True`-style existence,
  -- and the `Walk.nil`/`Walk.cons` case tags.
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hG.preconnected a b
  cases p with
  | nil => exact absurd rfl hab
  | cons h _ => exact ⟨_, _, h⟩

theorem exists_t178_attained (hG : G.Connected) :
    ∃ u v : V, G.Adj u v ∧ edgeNbrCard G u v = t178 G
      ∧ 2 ≤ t178 G ∧ t178 G ≤ Fintype.card V := by
  obtain ⟨u₀, v₀, h₀⟩ := exists_adj_of_connected178 G hG
  have h2 : 2 ≤ t178 G :=
    le_trans (two_le_edgeNbrCard_of_adj G h₀) (le_t178_of_adj G h₀)
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun u => Finset.univ.sup' Finset.univ_nonempty
      (fun v => if G.Adj u v then edgeNbrCard G u v else 0))
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun v => if G.Adj u v then edgeNbrCard G u v else 0)
  have ht : t178 G = if G.Adj u v then edgeNbrCard G u v else 0 := by
    unfold t178
    rw [hu, hv]
  by_cases hadj : G.Adj u v
  · refine ⟨u, v, hadj, ?_, h2, t178_le_card G⟩
    rw [ht, if_pos hadj]
  · rw [ht, if_neg hadj] at h2
    omega

theorem t178_eq_card_of_universal (hG : G.Connected)
    {v : V} (hv : Universal178 G v) :
    t178 G = Fintype.card V := by
  obtain ⟨x, hx⟩ := exists_ne v
  have hvx : G.Adj v x := hv x hx
  have hunion : G.neighborFinset v ∪ G.neighborFinset x = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro w
    by_cases hw : w = v
    · subst hw
      exact Finset.mem_union_right _
        (by simp [SimpleGraph.mem_neighborFinset, hvx.symm])
    · exact Finset.mem_union_left _
        (by simp [SimpleGraph.mem_neighborFinset, hv w hw])
  have hedge : edgeNbrCard G v x = Fintype.card V := by
    unfold edgeNbrCard
    rw [hunion, Finset.card_univ]
  apply le_antisymm (t178_le_card G)
  rw [← hedge]
  exact le_t178_of_adj G hvx
  -- This discharges the first component of `universal_case` once `t`
  -- is replaced by `t178`; the second component (card V ≤ Ls G + 1,
  -- star centred at v) still needs the repository's `Ls` definition
  -- (alignment item (1)). hG is in fact unused here: Nontrivial alone
  -- supplies x ≠ v and universality supplies the edge vx.

/- ---- Main theorem assembly modulo interfaces (added 2026-12-13
   17:43 +08:00, compiled 2026-12-17). Everything proved above is now wired
   into one statement: the conjecture for the concrete `lam178`/
   `t178` follows from exactly three external inputs, each isolated
   as a hypothesis so no repository definition is assumed:
     (i)   Lemma 1 for `Ls`:  t178 G ≤ Ls G + 2  (tree construction;
           needs `Ls` alignment item (1));
     (ii)  star bound: a universal vertex gives card V ≤ Ls G + 1
           (also item (1), incl. the n = 2 leaf convention);
     (iii) `b` witness interface + extraction of a maximum
           independent set I ⊆ N(v) with |I| = indepNeighborsCard
           (items (2) and (3)).
   The λ-vertex comes from `exists_lam178_attained`, the two
   b-bounds from the witness lemmas of 04:43/09:43, and t = card V
   in the universal case from `t178_eq_card_of_universal`; both
   case arithmetics are closed by `omega` (grid-checked in Python
   over 0..14/0..19, 2026-12-13 17:43). `push_neg` on
   ¬ Universal178 is the one tactic step whose exact output shape
   still needs confirming once compiled. -/

theorem conjecture178_of_interfaces (hG : G.Connected)
    (hLs_t : t178 G ≤ Ls G + 2)
    (hLs_star : ∀ v : V, Universal178 G v →
        Fintype.card V ≤ Ls G + 1)
    (hb : ∀ S : Finset V, (∃ c : V → Bool,
        ∀ a ∈ S, ∀ b' ∈ S, G.Adj a b' → c a ≠ c b') → S.card ≤ b G)
    (hI : ∀ v : V, ∃ I : Finset V,
        (∀ a ∈ I, G.Adj v a) ∧
        (∀ a ∈ I, ∀ b' ∈ I, ¬ G.Adj a b') ∧
        I.card = indepNeighborsCard G v) :
    lam178 G + t178 G ≤ Ls G + b G := by
  obtain ⟨v, hv⟩ := exists_lam178_attained G
  obtain ⟨I, hIN, hIind, hIcard⟩ := hI v
  by_cases hu : Universal178 G v
  · have ht : t178 G = Fintype.card V :=
      t178_eq_card_of_universal G hG hu
    have hstar : Fintype.card V ≤ Ls G + 1 := hLs_star v hu
    have hb1 : I.card + 1 ≤ b G :=
      lemma_bipartite_of_witness G hb hIN hIind
    omega
  · -- ¬ Universal178 gives a non-neighbour x ≠ v.
    unfold Universal178 at hu
    push_neg at hu
    obtain ⟨x, hxv, hxadj⟩ := hu
    have hb2 : I.card + 2 ≤ b G :=
      lemma_bipartite_nonuniversal_of_witness G hb hIN hIind hxv hxadj
    omega

/- ---- Weak-interface main theorem (added 2026-12-14 00:43 +08:00,
   compiled 2026-12-17). The three external inputs of
   `conjecture178_of_interfaces` are stronger than the proof uses:
   Lemma 1 is only invoked when the chosen lambda-vertex is
   non-universal, the star bound only when it is universal, and
   the independent-set extraction only at that one vertex (not at
   every vertex). The version below assumes exactly that, so the
   remaining alignment work is: prove Lemma 1 under the extra
   hypothesis "some lambda-vertex is non-universal" (in fact for
   the specific v below), the star bound only at a universal
   lambda-vertex, and extraction only at a lambda-vertex.
   Strictness of the weakening and the case arithmetic were
   grid-checked in Python (32,592 weak-hypothesis instances, plus
   explicit tuples where weak holds and the old unconditional
   hypotheses fail; hidden_files/lean-weak-2026-12-14-0043.py).
   That is a maths check, not Lean compilation. -/

theorem conjecture178_of_weak_interfaces (hG : G.Connected)
    (hLs_t : ∀ v : V, indepNeighborsCard G v = lam178 G →
        ¬ Universal178 G v → t178 G ≤ Ls G + 2)
    (hLs_star : ∀ v : V, indepNeighborsCard G v = lam178 G →
        Universal178 G v → Fintype.card V ≤ Ls G + 1)
    (hb : ∀ S : Finset V, (∃ c : V → Bool,
        ∀ a ∈ S, ∀ b' ∈ S, G.Adj a b' → c a ≠ c b') → S.card ≤ b G)
    (hI : ∀ v : V, indepNeighborsCard G v = lam178 G →
        ∃ I : Finset V,
        (∀ a ∈ I, G.Adj v a) ∧
        (∀ a ∈ I, ∀ b' ∈ I, ¬ G.Adj a b') ∧
        I.card = indepNeighborsCard G v) :
    lam178 G + t178 G ≤ Ls G + b G := by
  obtain ⟨v, hv⟩ := exists_lam178_attained G
  obtain ⟨I, hIN, hIind, hIcard⟩ := hI v hv
  by_cases hu : Universal178 G v
  · have ht : t178 G = Fintype.card V :=
      t178_eq_card_of_universal G hG hu
    have hstar : Fintype.card V ≤ Ls G + 1 := hLs_star v hv hu
    have hb1 : I.card + 1 ≤ b G :=
      lemma_bipartite_of_witness G hb hIN hIind
    omega
  · have hLs : t178 G ≤ Ls G + 2 := hLs_t v hv hu
    unfold Universal178 at hu
    push_neg at hu
    obtain ⟨x, hxv, hxadj⟩ := hu
    have hb2 : I.card + 2 ≤ b G :=
      lemma_bipartite_nonuniversal_of_witness G hb hIN hIind hxv hxadj
    omega

/- Round-1 (2026-12-17): with the concrete local definitions of `b`
   and `indepNeighborsCard` above, interfaces (iii) and (iv) are
   discharged; only the two `Ls` inputs remain. -/
theorem conjecture178_of_Ls_interfaces (hG : G.Connected)
    (hLs_t : ∀ v : V, indepNeighborsCard G v = lam178 G →
        ¬ Universal178 G v → t178 G ≤ Ls G + 2)
    (hLs_star : ∀ v : V, indepNeighborsCard G v = lam178 G →
        Universal178 G v → Fintype.card V ≤ Ls G + 1) :
    lam178 G + t178 G ≤ Ls G + b G :=
  conjecture178_of_weak_interfaces G hG hLs_t hLs_star
    (fun S hS => b_le_of_bipartite_witness G S hS)
    (fun v _ => exists_indepNeighborsCard_witness G v)

#print axioms conjecture178_of_Ls_interfaces

/- ---- Round 2 (2026-12-17): concrete `Ls` definition, star bound,
   Lemma 1 (pendant extension), and the unconditional main theorem.

   `leafCount178 H` counts vertices of degree 1 (via `neighborSet`
   cardinality, avoiding decidability instances). For a tree on
   n = 2 vertices both endpoints have degree 1, so the count is 2,
   matching the paper's convention Ls(K2) = 2.
   `Ls178 G` is the maximum leaf count over spanning trees of G,
   expressed with `Nat.findGreatest` bounded by n. -/

noncomputable def leafCount178 (H : SimpleGraph V) : ℕ :=
  (Finset.univ.filter (fun v => (H.neighborSet v).ncard = 1)).card

noncomputable def Ls178 (G : SimpleGraph V) : ℕ :=
  @Nat.findGreatest
    (fun k => ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      k ≤ leafCount178 T)
    (Classical.decPred _)
    (Fintype.card V)

theorem leafCount178_le_card (H : SimpleGraph V) :
    leafCount178 H ≤ Fintype.card V := by
  unfold leafCount178
  calc (Finset.univ.filter (fun v => (H.neighborSet v).ncard = 1)).card
      ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = Fintype.card V := Finset.card_univ

/-- Any spanning tree of `G` lower-bounds `Ls178 G` by its leaf count. -/
theorem le_Ls178_of_isTree {T : SimpleGraph V} (hTle : T ≤ G)
    (hT : T.IsTree) {m : ℕ} (hm : m ≤ leafCount178 T) :
    m ≤ Ls178 G := by
  unfold Ls178
  exact @Nat.le_findGreatest _ _ (Classical.decPred _) _
    (le_trans hm (leafCount178_le_card T)) ⟨T, hTle, hT, hm⟩

/-- Star bound: a universal vertex gives `card V ≤ Ls178 G + 1`. -/
theorem card_le_Ls178_add_one_of_universal {v : V}
    (hv : Universal178 G v) :
    Fintype.card V ≤ Ls178 G + 1 := by
  have hle : SimpleGraph.starGraph v ≤ G := by
    rw [SimpleGraph.starGraph_le_iff]
    intro w hw
    exact hv w (Ne.symm hw)
  -- Every w ≠ v is a leaf of the star: its only neighbour is v.
  have hleaf : ∀ w : V, w ≠ v →
      ((SimpleGraph.starGraph v).neighborSet w).ncard = 1 := by
    intro w hw
    have hset : (SimpleGraph.starGraph v).neighborSet w = {v} := by
      ext x
      simp only [SimpleGraph.mem_neighborSet, SimpleGraph.starGraph_adj,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, rfl | rfl⟩
        · exact absurd rfl hw
        · rfl
      · intro hx
        subst hx
        exact ⟨hw, Or.inr rfl⟩
    rw [hset, Set.ncard_singleton]
  have hcount : Fintype.card V - 1 ≤
      leafCount178 (SimpleGraph.starGraph v) := by
    unfold leafCount178
    have hsub : Finset.univ \ {v} ⊆
        Finset.univ.filter
          (fun w => ((SimpleGraph.starGraph v).neighborSet w).ncard = 1) := by
      intro w hw
      simp only [Finset.mem_sdiff, Finset.mem_singleton] at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hleaf w hw.2
    calc Fintype.card V - 1 = (Finset.univ \ {v}).card := by
            simp [Finset.card_sdiff]
      _ ≤ _ := Finset.card_le_card hsub
  have hLs := le_Ls178_of_isTree G hle
    (SimpleGraph.isTree_starGraph v) hcount
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
  omega

/-- Leaves of `H` counted only inside a finset `S` (used while a
spanning tree is being built vertex by vertex). -/
noncomputable def leavesIn178 (H : SimpleGraph V) (S : Finset V) : ℕ :=
  (S.filter (fun v => (H.neighborSet v).ncard = 1)).card

theorem neighborSet_sup_edge (H : SimpleGraph V) (x y w : V) :
    (H ⊔ SimpleGraph.edge x y).neighborSet w =
      H.neighborSet w ∪ (SimpleGraph.edge x y).neighborSet w := by
  ext z
  simp [SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj]

theorem neighborSet_edge_self_left {x y : V} (hxy : x ≠ y) :
    (SimpleGraph.edge x y).neighborSet x = {y} := by
  ext z
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.edge_adj,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨-, rfl⟩ | ⟨h, -⟩, -⟩
    · rfl
    · exact (hxy h).elim
  · intro hz
    subst hz
    exact ⟨Or.inl ⟨trivial, rfl⟩, hxy⟩

theorem neighborSet_edge_self_right {x y : V} (hxy : x ≠ y) :
    (SimpleGraph.edge x y).neighborSet y = {x} := by
  ext z
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.edge_adj,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h, -⟩ | ⟨-, rfl⟩, -⟩
    · exact (hxy h.symm).elim
    · rfl
  · intro hz
    subst hz
    exact ⟨Or.inr ⟨trivial, rfl⟩, fun h => hxy h.symm⟩

theorem neighborSet_edge_of_ne {x y w : V} (hxw : w ≠ x) (hyw : w ≠ y) :
    (SimpleGraph.edge x y).neighborSet w = ∅ := by
  ext z
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.edge_adj,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩
  · exact hxw h
  · exact hyw h

/-- Pendant step: attaching a new isolated vertex `x` to `y ∈ S`
does not decrease the leaf count inside the grown set. -/
theorem leavesIn178_sup_edge_ge {H : SimpleGraph V} {S : Finset V}
    {x y : V} (hxS : x ∉ S) (hyS : y ∈ S) (hxy : x ≠ y)
    (hxiso : ∀ b : V, ¬ H.Adj x b) :
    leavesIn178 H S ≤
      leavesIn178 (H ⊔ SimpleGraph.edge x y) (insert x S) := by
  have hxleaf :
      ((H ⊔ SimpleGraph.edge x y).neighborSet x).ncard = 1 := by
    rw [neighborSet_sup_edge, neighborSet_edge_self_left hxy]
    have hempty : H.neighborSet x = ∅ := by
      ext z
      simp [SimpleGraph.mem_neighborSet, hxiso z]
    rw [hempty, Set.empty_union, Set.ncard_singleton]
  have hsame : ∀ w : V, w ≠ x → w ≠ y →
      ((H ⊔ SimpleGraph.edge x y).neighborSet w).ncard =
        (H.neighborSet w).ncard := by
    intro w hwx hwy
    rw [neighborSet_sup_edge, neighborSet_edge_of_ne hwx hwy,
      Set.union_empty]
  -- leaves in insert x S = leaves in S (for H') + 1, since x is a leaf
  have hgrow : leavesIn178 (H ⊔ SimpleGraph.edge x y) (insert x S) =
      leavesIn178 (H ⊔ SimpleGraph.edge x y) S + 1 := by
    unfold leavesIn178
    rw [Finset.filter_insert]
    simp only [hxleaf, if_true]
    rw [Finset.card_insert_of_notMem]
    intro hmem
    exact hxS (Finset.mem_of_mem_filter x hmem)
  -- leaves of H in S can drop by at most one (only y may stop being a leaf)
  have hdrop : leavesIn178 H S ≤
      leavesIn178 (H ⊔ SimpleGraph.edge x y) S + 1 := by
    unfold leavesIn178
    have hsub : S.filter (fun v => (H.neighborSet v).ncard = 1) ⊆
        insert y (S.filter
          (fun v => ((H ⊔ SimpleGraph.edge x y).neighborSet v).ncard = 1)) := by
      intro w hw
      simp only [Finset.mem_filter] at hw
      by_cases hwy : w = y
      · subst hwy
        exact Finset.mem_insert_self w _
      · have hwx : w ≠ x := fun h => hxS (h ▸ hw.1)
        apply Finset.mem_insert_of_mem
        simp only [Finset.mem_filter]
        exact ⟨hw.1, by rw [hsame w hwx hwy]; exact hw.2⟩
    calc (S.filter (fun v => (H.neighborSet v).ncard = 1)).card
        ≤ (insert y (S.filter
            (fun v => ((H ⊔ SimpleGraph.edge x y).neighborSet v).ncard
              = 1))).card := Finset.card_le_card hsub
      _ ≤ (S.filter
            (fun v => ((H ⊔ SimpleGraph.edge x y).neighborSet v).ncard
              = 1)).card + 1 := Finset.card_insert_le _ _
  omega

/-- In a connected graph, a nonempty proper finset has a crossing edge. -/
theorem exists_adj_mem_of_connected178 (hG : G.Connected)
    {S : Finset V} (hSne : S.Nonempty) (hSproper : S ≠ Finset.univ) :
    ∃ x : V, x ∉ S ∧ ∃ y : V, y ∈ S ∧ G.Adj x y := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, haS⟩ := hSne
  obtain ⟨b, hbS⟩ : ∃ b : V, b ∉ S := by
    by_contra h
    push Not at h
    exact hSproper (Finset.eq_univ_of_forall h)
  -- No crossing edge means walks ending in S start in S.
  have key : ∀ {c d : V}, G.Walk c d → d ∈ S → c ∈ S := by
    intro c d p
    induction p with
    | nil => intro hd; exact hd
    | cons h p ih =>
      intro hd
      have hnext := ih hd
      by_contra hc
      exact hcon _ hc _ hnext h
  obtain ⟨p⟩ := hG.preconnected b a
  exact hbS (key p haS)

/-- Pendant extension: an acyclic subgraph spanning a connected
finset `S` (with no edges incident outside `S`) extends to a
spanning tree of the connected graph `G` without losing leaves. -/
theorem exists_isTree_leafCount_ge_aux (hG : G.Connected) :
    ∀ (k : ℕ) (S : Finset V) (H : SimpleGraph V),
      (Finset.univ \ S).card = k → H ≤ G → H.IsAcyclic →
      (∀ a ∈ S, ∀ b ∈ S, H.Reachable a b) →
      (∀ a : V, a ∉ S → ∀ b : V, ¬ H.Adj a b) →
      S.Nonempty →
      ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
        leavesIn178 H S ≤ leafCount178 T := by
  intro k
  induction k with
  | zero =>
    intro S H hk hHle hHacyc hSconn _ hSne
    have hSuniv : S = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro x
      by_contra hx
      have : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ x, hx⟩
      rw [Finset.card_eq_zero] at hk
      rw [hk] at this
      exact Finset.notMem_empty x this
    obtain ⟨a, -⟩ := hSne
    have hpre : H.Preconnected := fun x y =>
      hSconn x (by rw [hSuniv]; exact Finset.mem_univ x)
        y (by rw [hSuniv]; exact Finset.mem_univ y)
    have hconn : H.Connected := ⟨hpre⟩
    refine ⟨H, hHle, ⟨hconn, hHacyc⟩, ?_⟩
    rw [hSuniv]
    exact le_rfl
  | succ k ih =>
    intro S H hk hHle hHacyc hSconn hSsupp hSne
    have hSproper : S ≠ Finset.univ := by
      intro h
      rw [h] at hk
      simp at hk
    obtain ⟨x, hxS, y, hyS, hxyadj⟩ :=
      exists_adj_mem_of_connected178 G hG hSne hSproper
    have hxy : x ≠ y := fun h => hxS (h ▸ hyS)
    set H' := H ⊔ SimpleGraph.edge x y with hH'def
    have hH'le : H' ≤ G :=
      sup_le hHle ((SimpleGraph.edge_le_iff G).mpr (Or.inr hxyadj))
    have hnreach : ¬ H.Reachable x y := by
      rintro ⟨p⟩
      cases p with
      | nil => exact hxS hyS
      | cons h _ => exact hSsupp x hxS _ h
    have hH'acyc : H'.IsAcyclic :=
      hHacyc.sup_edge_of_not_reachable hnreach
    have hedge_adj : H'.Adj x y :=
      (le_sup_right : SimpleGraph.edge x y ≤ H')
        ((SimpleGraph.edge_adj x y x y).mpr ⟨Or.inl ⟨rfl, rfl⟩, hxy⟩)
    have hS'conn : ∀ a ∈ insert x S, ∀ b ∈ insert x S,
        H'.Reachable a b := by
      intro a ha b hb
      simp only [Finset.mem_insert] at ha hb
      rcases ha with rfl | haS <;> rcases hb with rfl | hbS
      · exact SimpleGraph.Reachable.refl _
      · exact (SimpleGraph.Adj.reachable hedge_adj).trans
          ((hSconn y hyS b hbS).mono le_sup_left)
      · exact ((hSconn a haS y hyS).mono le_sup_left).trans
          (SimpleGraph.Adj.reachable hedge_adj.symm)
      · exact (hSconn a haS b hbS).mono le_sup_left
    have hS'supp : ∀ a : V, a ∉ insert x S → ∀ b : V, ¬ H'.Adj a b := by
      intro a ha b hab
      simp only [Finset.mem_insert, not_or] at ha
      rw [hH'def, SimpleGraph.sup_adj] at hab
      rcases hab with h | h
      · exact hSsupp a ha.2 b h
      · rw [SimpleGraph.edge_adj] at h
        rcases h.1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact ha.1 rfl
        · exact ha.2 hyS
    have hcard : (Finset.univ \ insert x S).card = k := by
      have hxmem : x ∈ Finset.univ \ S :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩
      have h1 : Finset.univ \ insert x S = (Finset.univ \ S).erase x := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_univ,
          Finset.mem_erase, true_and]
        tauto
      rw [h1, Finset.card_erase_of_mem hxmem, hk]
      omega
    obtain ⟨T, hTle, hTtree, hTleaf⟩ := ih (insert x S) H' hcard
      hH'le hH'acyc hS'conn hS'supp ⟨x, Finset.mem_insert_self x S⟩
    exact ⟨T, hTle, hTtree,
      le_trans (leavesIn178_sup_edge_ge hxS hyS hxy
        (hSsupp x hxS)) hTleaf⟩

theorem exists_isTree_leafCount_ge (hG : G.Connected)
    {S : Finset V} {H : SimpleGraph V} (hHle : H ≤ G)
    (hHacyc : H.IsAcyclic)
    (hSconn : ∀ a ∈ S, ∀ b ∈ S, H.Reachable a b)
    (hSsupp : ∀ a : V, a ∉ S → ∀ b : V, ¬ H.Adj a b)
    (hSne : S.Nonempty) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      leavesIn178 H S ≤ leafCount178 T :=
  exists_isTree_leafCount_ge_aux G hG _ S H rfl hHle hHacyc hSconn
    hSsupp hSne

/-- Initial tree for Lemma 1: given an edge `u v` and a finset `A`
disjoint from `{u, v}` whose every element is adjacent in `G` to
`u` or to `v`, there is an acyclic subgraph of `G` spanning
`{u, v} ∪ A`, connected there, with no edges incident outside,
and every element of `A` a leaf. Built by pendant additions. -/
theorem exists_initial_tree178 {u v : V} (huv : G.Adj u v)
    {A : Finset V} (huA : u ∉ A) (hvA : v ∉ A)
    (hA : ∀ s ∈ A, G.Adj s u ∨ G.Adj s v) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsAcyclic ∧
      (∀ a ∈ insert u (insert v A), ∀ b ∈ insert u (insert v A),
        H.Reachable a b) ∧
      (∀ a : V, a ∉ insert u (insert v A) → ∀ b : V, ¬ H.Adj a b) ∧
      (∀ a ∈ A, (H.neighborSet a).ncard = 1) := by
  have huv' : u ≠ v := G.ne_of_adj huv
  -- Induction over subsets of A, adding one pendant leaf at a time.
  have key : ∀ A' : Finset V, A' ⊆ A →
      ∃ H : SimpleGraph V, H ≤ G ∧ H.IsAcyclic ∧
        (∀ a ∈ insert u (insert v A'), ∀ b ∈ insert u (insert v A'),
          H.Reachable a b) ∧
        (∀ a : V, a ∉ insert u (insert v A') → ∀ b : V, ¬ H.Adj a b) ∧
        (∀ a ∈ A', (H.neighborSet a).ncard = 1) := by
    intro A'
    induction A' using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨SimpleGraph.edge u v,
        (SimpleGraph.edge_le_iff G).mpr (Or.inr huv), ?_, ?_, ?_,
        fun a ha => absurd ha (Finset.notMem_empty a)⟩
      · -- edge u v ≤ starGraph u, which is acyclic
        apply (SimpleGraph.isAcyclic_starGraph u).anti
        rw [SimpleGraph.edge_le_iff]
        right
        simp [SimpleGraph.starGraph_adj, huv']
      · intro a ha b hb
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at ha hb
        have hedge : (SimpleGraph.edge u v).Adj u v :=
          (SimpleGraph.edge_adj u v u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv'⟩
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact SimpleGraph.Reachable.refl _
        · exact hedge.reachable
        · exact hedge.symm.reachable
        · exact SimpleGraph.Reachable.refl _
      · intro a ha b hab
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false,
          not_or] at ha
        rw [SimpleGraph.edge_adj] at hab
        rcases hab.1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact ha.1 rfl
        · exact ha.2 rfl
    | insert a A' haA' ih =>
      intro hsub
      have haA : a ∈ A := hsub (Finset.mem_insert_self a A')
      have hA'sub : A' ⊆ A :=
        fun s hs => hsub (Finset.mem_insert_of_mem hs)
      obtain ⟨H, hHle, hHacyc, hconn, hsupp, hleaf⟩ := ih hA'sub
      have hau : a ≠ u := fun h => huA (h ▸ haA)
      have hav : a ≠ v := fun h => hvA (h ▸ haA)
      obtain ⟨w, hwuv, hwadj⟩ : ∃ w : V, (w = u ∨ w = v) ∧ G.Adj a w := by
        rcases hA a haA with h | h
        · exact ⟨u, Or.inl rfl, h⟩
        · exact ⟨v, Or.inr rfl, h⟩
      have haw : a ≠ w := by
        rcases hwuv with rfl | rfl
        · exact hau
        · exact hav
      have hwold : w ∈ insert u (insert v A') := by
        rcases hwuv with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ A')
      have haold : a ∉ insert u (insert v A') := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hau, hav, haA'⟩
      set H' := H ⊔ SimpleGraph.edge a w with hH'def
      have hedge_adj : H'.Adj a w :=
        (le_sup_right : SimpleGraph.edge a w ≤ H')
          ((SimpleGraph.edge_adj a w a w).mpr ⟨Or.inl ⟨rfl, rfl⟩, haw⟩)
      refine ⟨H', sup_le hHle
        ((SimpleGraph.edge_le_iff G).mpr (Or.inr hwadj)), ?_, ?_, ?_, ?_⟩
      · apply hHacyc.sup_edge_of_not_reachable
        rintro ⟨p⟩
        cases p with
        | nil => exact haold hwold
        | cons h _ => exact hsupp a haold _ h
      · intro c hc d hd
        have hmem : ∀ z : V, z ∈ insert u (insert v (insert a A')) →
            z = a ∨ z ∈ insert u (insert v A') := by
          intro z hz
          simp only [Finset.mem_insert] at hz ⊢
          tauto
        rcases hmem c hc with rfl | hc' <;> rcases hmem d hd with rfl | hd'
        · exact SimpleGraph.Reachable.refl _
        · exact hedge_adj.reachable.trans
            ((hconn w hwold d hd').mono le_sup_left)
        · exact ((hconn c hc' w hwold).mono le_sup_left).trans
            hedge_adj.symm.reachable
        · exact (hconn c hc' d hd').mono le_sup_left
      · intro c hc d hcd
        have hc' : c ∉ insert u (insert v A') := by
          intro h
          apply hc
          simp only [Finset.mem_insert] at h ⊢
          tauto
        have hca : c ≠ a := by
          intro h
          apply hc
          rw [h]
          simp
        rw [hH'def, SimpleGraph.sup_adj] at hcd
        rcases hcd with h | h
        · exact hsupp c hc' d h
        · rw [SimpleGraph.edge_adj] at h
          rcases h.1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact hca rfl
          · exact hc' hwold
      · intro s hs
        simp only [Finset.mem_insert] at hs
        rcases hs with rfl | hsA'
        · rw [neighborSet_sup_edge, neighborSet_edge_self_left haw]
          have hempty : H.neighborSet s = ∅ := by
            ext z
            simp [SimpleGraph.mem_neighborSet, hsupp s haold z]
          rw [hempty, Set.empty_union, Set.ncard_singleton]
        · have hsa : s ≠ a := fun h => haA' (h ▸ hsA')
          have hsw : s ≠ w := by
            rcases hwuv with rfl | rfl
            · exact fun h => huA (h ▸ hA'sub hsA')
            · exact fun h => hvA (h ▸ hA'sub hsA')
          rw [neighborSet_sup_edge, neighborSet_edge_of_ne hsa hsw,
            Set.union_empty]
          exact hleaf s hsA'
  exact key A (Finset.Subset.refl A)

/-- Lemma 1: `t178 G ≤ Ls178 G + 2` for connected `G`. -/
theorem t178_le_Ls178_add_two (hG : G.Connected) :
    t178 G ≤ Ls178 G + 2 := by
  obtain ⟨u, v, huv, ht_eq, ht2, -⟩ := exists_t178_attained G hG
  have huv' : u ≠ v := G.ne_of_adj huv
  set S0 := G.neighborFinset u ∪ G.neighborFinset v with hS0def
  have huS0 : u ∈ S0 :=
    Finset.mem_union_right _ (by
      simp [SimpleGraph.mem_neighborFinset, huv.symm])
  have hvS0 : v ∈ S0 :=
    Finset.mem_union_left _ (by
      simp [SimpleGraph.mem_neighborFinset, huv])
  set A := S0 \ {u, v} with hAdef
  have huA : u ∉ A := by simp [hAdef]
  have hvA : v ∉ A := by simp [hAdef]
  have hAadj : ∀ s ∈ A, G.Adj s u ∨ G.Adj s v := by
    intro s hs
    have hsS0 : s ∈ S0 := (Finset.mem_sdiff.mp hs).1
    rw [hS0def] at hsS0
    simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset] at hsS0
    rcases hsS0 with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  obtain ⟨H, hHle, hHacyc, hconn, hsupp, hleaf⟩ :=
    exists_initial_tree178 G huv huA hvA hAadj
  have hSeq : insert u (insert v A) = S0 := by
    ext z
    simp only [Finset.mem_insert, hAdef, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | ⟨h, -⟩)
      · exact huS0
      · exact hvS0
      · exact h
    · intro hz
      by_cases hzu : z = u
      · exact Or.inl hzu
      · by_cases hzv : z = v
        · exact Or.inr (Or.inl hzv)
        · exact Or.inr (Or.inr ⟨hz, by simp [hzu, hzv]⟩)
  obtain ⟨T, hTle, hTtree, hTleaf⟩ := exists_isTree_leafCount_ge G hG
    hHle hHacyc (by rwa [hSeq] at hconn) (by rwa [hSeq] at hsupp)
    ⟨u, huS0⟩
  have hAleaves : A.card ≤ leavesIn178 H S0 := by
    unfold leavesIn178
    apply Finset.card_le_card
    intro s hs
    simp only [Finset.mem_filter]
    exact ⟨(Finset.mem_sdiff.mp hs).1, hleaf s hs⟩
  have hcardA : A.card + 2 = t178 G := by
    have h1 : A.card = S0.card - 2 := by
      have hsub : ({u, v} : Finset V) ⊆ S0 := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact huS0
        · exact hvS0
      rw [hAdef, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hsub, Finset.card_pair huv']
    have h2 : S0.card = t178 G := ht_eq
    omega
  have hLs : A.card ≤ Ls178 G :=
    le_Ls178_of_isTree G hTle hTtree (le_trans hAleaves hTleaf)
  omega

/-- WOWII Conjecture 178, unconditional: for every connected graph
on at least two vertices, `lam178 G + t178 G ≤ Ls178 G + b G`,
with the concrete definitions of this file. -/
theorem conjecture178 (hG : G.Connected) :
    lam178 G + t178 G ≤ Ls178 G + b G :=
  conjecture178_of_Ls_interfaces (Ls := Ls178) G hG
    (fun _ _ _ => t178_le_Ls178_add_two G hG)
    (fun v _ hv => card_le_Ls178_add_one_of_universal G hv)

#print axioms t178_le_Ls178_add_two
#print axioms card_le_Ls178_add_one_of_universal
#print axioms conjecture178
