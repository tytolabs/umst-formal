-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: MIT
/-
  UMST-Formal: Urge/HilbertPersist.lean

  Meso acting Urge — §12.7 persist Hilbert (acting) distinct from occupancy Hilbert (knowing).
  Acting fiber only — refuse fuse with knowing occupancy Hilbert.

  The persist key is the two-dimensional Hilbert curve of umst-math (`manifold::hilbert` d2xy and xy2d) over
  Nat at order n. Every law below is proved for every order n by induction and twinned in
  Coq/UrgeHilbertPersist.v, Agda/UrgeHilbertPersist.agda and Haskell/UMST/UrgeHilbertPersist.hs:
  the grid is non-empty, the quarter equations, the curve maps the 4^n indices onto the 2^n × 2^n cells and back
  (round trip in both directions), it runs from (0, 0) to (2^n − 1, 0), consecutive indices name cells at
  Manhattan distance 1, an index or a cell outside the grid is refused (`none`), and the persist key decodes to
  its reduced coordinates while two sequence numbers one side apart share a key (the key is not injective).

  Sole physical law: the `SecondLaw` predicate; `LandauerLaw.physicalSecondLaw` is its erase instance (imported, not re-declared; no project `axiom`).
  Adds **zero** Lean `axiom` declarations. Zero sorry.
-/

import Compat.Gate
import Excitement
import ExcitementProofs
import LandauerLaw
import Urge.ExcitementImport

open Real Finset UMST UMST.Core UMST.LandauerLaw UMST.Excitement UMST.Urge.ExcitementImport

namespace UMST.Urge.HilbertPersist

-- ================================================================
-- SECTION 1: Acting persist Hilbert carriers (§12.7 acting fiber)
-- ================================================================

/-- Acting meso role tag — persist Hilbert indexes Device-tier sled keys. -/
inductive HilbertPersistRole where
  | persistActing
  deriving DecidableEq, Repr

/-- Knowing occupancy Hilbert is **not** on this acting fiber — cite only for refuse. -/
inductive OccupancyKnowingHilbertRefused where
  | fusePersistIntoOccupancy
  | fuseOccupancyIntoPersist
  | knowingFiberNotOnActingMeso
  deriving DecidableEq, Repr

/-- UCRS stamp surrogate carried through persist Hilbert morphism. -/
structure PersistHilbertUcrsStamp where
  seq         : Nat
  wallHasT    : Bool

/-- MergeSafe certificate surrogate — persist must not violate tier disjointness. -/
structure PersistHilbertMergeSafeCert where
  mergeSafe : Bool

/-- Persist Hilbert index — typed acting meso sled key layout (§12.7 acting). -/
structure PersistHilbertIndex where
  raw         : Nat
  bits        : Nat

/-- Snapshot identity at persist source (content-addressed surrogate). -/
structure PersistHilbertSnapshot where
  snapshotId          : Nat
  head                : ThermodynamicState
  ucrs                : PersistHilbertUcrsStamp
  mergeSafeCert       : PersistHilbertMergeSafeCert
  provenanceIntact    : Bool
  index               : PersistHilbertIndex

/-- Witness bundle a persist Hilbert morphism must preserve (§12.7). -/
structure PersistHilbertWitness where
  ucrs                : PersistHilbertUcrsStamp
  mergeSafeCert       : PersistHilbertMergeSafeCert
  provenanceIntact    : Bool
  index               : PersistHilbertIndex

/-- Typed persist Hilbert morphism — admissible acting transition, not fuse. -/
structure PersistHilbertMorphism where
  morphismFrom        : PersistHilbertSnapshot
  witness             : PersistHilbertWitness
  excitementSelected  : Bool

/-- Fail-closed persist Hilbert errors — positive refuse, not silent no-op. -/
inductive PersistHilbertRefusal where
  | fuseOccupancyRefused
  | gateRejected (seq : Nat)
  | mergeUnsafe (snapshotId : Nat)
  | provenanceLoss (snapshotId : Nat)
  | knowingFiberFuseRefused
  deriving Repr

/-- Verdict of a persist Hilbert operation class. -/
inductive PersistHilbertVerdict where
  | morphismOk
  | fuseOccupancyRefused
  | inadmissible
  deriving DecidableEq, Repr

-- ================================================================
-- SECTION 2: §12.7 admissibility conjunct + fuse refuse
-- ================================================================

/-- §12.7 admissibility conjunct inputs (surrogate). -/
structure PersistAdmissibilityConjunct where
  gateOk                  : Bool
  mergeSafe               : Bool
  excitementPreserves     : Bool

def persistConjunctAdmits (c : PersistAdmissibilityConjunct) : Bool :=
  c.gateOk && c.mergeSafe && c.excitementPreserves

/-- Classify fuse attempt vs typed morphism without performing I/O. -/
def evaluatePersistHilbertOperation (attemptsFuse : Bool) : PersistHilbertVerdict :=
  if attemptsFuse then .fuseOccupancyRefused else .morphismOk

def refuseHilbertFuseOccupancy : OccupancyKnowingHilbertRefused :=
  .fusePersistIntoOccupancy

def refuseKnowingFiberFuse : OccupancyKnowingHilbertRefused :=
  .knowingFiberNotOnActingMeso

def witnessFromPersistSnapshot (s : PersistHilbertSnapshot) : PersistHilbertWitness :=
  { ucrs := s.ucrs
    mergeSafeCert := s.mergeSafeCert
    provenanceIntact := s.provenanceIntact
    index := s.index }

/-- Attempt typed persist Hilbert morphism — fail closed on inadmissibility. -/
def applyPersistHilbertMorphism (snapshot : PersistHilbertSnapshot)
    (conjunct : PersistAdmissibilityConjunct) (excitementSelected : Bool)
    (attemptsFuse : Bool) : PersistHilbertMorphism ⊕ PersistHilbertRefusal :=
  if attemptsFuse then
    Sum.inr .fuseOccupancyRefused
  else if !persistConjunctAdmits conjunct then
    Sum.inr (.gateRejected snapshot.ucrs.seq)
  else if !snapshot.mergeSafeCert.mergeSafe then
    Sum.inr (.mergeUnsafe snapshot.snapshotId)
  else if !snapshot.provenanceIntact then
    Sum.inr (.provenanceLoss snapshot.snapshotId)
  else if !excitementSelected then
    Sum.inr .knowingFiberFuseRefused
  else
    Sum.inl
      { morphismFrom := snapshot
        witness := witnessFromPersistSnapshot snapshot
        excitementSelected := excitementSelected }

-- ================================================================
-- SECTION 4: the two-dimensional Hilbert curve of order n over Nat
-- ================================================================

/-- Side of the order-`n` grid, 2^n. -/
def side : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * side n

/-- Number of cells of the order-`n` grid, 4^n. -/
def cells : Nat → Nat
  | 0 => 1
  | n + 1 => 4 * cells n

/-- The grid is never empty (hilbert2.grid_pos). -/
theorem grid_pos : ∀ n, 0 < side n ∧ 0 < cells n
  | 0 => by decide
  | n + 1 => by have := grid_pos n; simp only [side, cells]; omega

/-- Index to cell. The quarter of `d` picks the quadrant; quadrant 0 swaps the axes, quadrants 1 and 2
translate, quadrant 3 reflects through the anti-diagonal and translates (umst-math `d2xy`). -/
def d2xy : Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | n + 1, d =>
    if d < cells n then
      ((d2xy n d).2, (d2xy n d).1)
    else if d < 2 * cells n then
      ((d2xy n (d - cells n)).1, (d2xy n (d - cells n)).2 + side n)
    else if d < 3 * cells n then
      ((d2xy n (d - 2 * cells n)).1 + side n, (d2xy n (d - 2 * cells n)).2 + side n)
    else
      (side n + (side n - 1 - (d2xy n (d - 3 * cells n)).2), side n - 1 - (d2xy n (d - 3 * cells n)).1)

/-- Cell to index, the inverse of `d2xy` on the grid (umst-math `xy2d`). -/
def xy2d : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y =>
    if x < side n then
      if y < side n then xy2d n y x
      else cells n + xy2d n x (y - side n)
    else
      if y < side n then 3 * cells n + xy2d n (side n - 1 - y) (side n - 1 - (x - side n))
      else 2 * cells n + xy2d n (x - side n) (y - side n)

/-- Manhattan distance of two grid cells. -/
def manhattan (p q : Nat × Nat) : Nat :=
  (p.1 - q.1) + (q.1 - p.1) + (p.2 - q.2) + (q.2 - p.2)

/-- The quarter equations (hilbert2.quarters): on each quarter of the order-(n+1) indices the curve is the
order-n curve under the quadrant's swap (0), translations (1, 2) or anti-diagonal reflection and translation (3). -/
theorem d2xy_quarters (n : Nat) :
    (∀ d, d < cells n → d2xy (n + 1) d = ((d2xy n d).2, (d2xy n d).1)) ∧
    (∀ d, cells n ≤ d → d < 2 * cells n →
      d2xy (n + 1) d = ((d2xy n (d - cells n)).1, (d2xy n (d - cells n)).2 + side n)) ∧
    (∀ d, 2 * cells n ≤ d → d < 3 * cells n →
      d2xy (n + 1) d =
        ((d2xy n (d - 2 * cells n)).1 + side n, (d2xy n (d - 2 * cells n)).2 + side n)) ∧
    (∀ d, 3 * cells n ≤ d →
      d2xy (n + 1) d =
        (side n + (side n - 1 - (d2xy n (d - 3 * cells n)).2), side n - 1 - (d2xy n (d - 3 * cells n)).1)) :=
  ⟨fun d h => by rw [d2xy, if_pos h],
   fun d h0 h => by rw [d2xy, if_neg (by omega), if_pos h],
   fun d h0 h => by rw [d2xy, if_neg (by omega), if_neg (by omega), if_pos h],
   fun d h0 => by rw [d2xy, if_neg (by omega), if_neg (by omega), if_neg (by omega)]⟩

/-- Every index of the grid lands on a cell of the grid. -/
theorem d2xy_lt : ∀ n d, d < cells n → (d2xy n d).1 < side n ∧ (d2xy n d).2 < side n
  | 0, d, _ => by simp [d2xy, side]
  | n + 1, d, h => by
    have hc : cells (n + 1) = 4 * cells n := rfl
    have hs : side (n + 1) = 2 * side n := rfl
    rw [hc] at h
    rw [hs]
    by_cases h1 : d < cells n
    · obtain ⟨a, b⟩ := d2xy_lt n d h1
      rw [(d2xy_quarters n).1 d h1]; exact ⟨by omega, by omega⟩
    by_cases h2 : d < 2 * cells n
    · obtain ⟨a, b⟩ := d2xy_lt n (d - cells n) (by omega)
      rw [(d2xy_quarters n).2.1 d (by omega) h2]; exact ⟨by omega, by omega⟩
    by_cases h3 : d < 3 * cells n
    · obtain ⟨a, b⟩ := d2xy_lt n (d - 2 * cells n) (by omega)
      rw [(d2xy_quarters n).2.2.1 d (by omega) h3]; exact ⟨by omega, by omega⟩
    · obtain ⟨a, b⟩ := d2xy_lt n (d - 3 * cells n) (by omega)
      rw [(d2xy_quarters n).2.2.2 d (by omega)]; exact ⟨by omega, by omega⟩

/-- Every cell of the grid has an index of the grid. -/
theorem xy2d_lt : ∀ n x y, x < side n → y < side n → xy2d n x y < cells n
  | 0, _, _, _, _ => by simp [xy2d, cells]
  | n + 1, x, y, hx, hy => by
    have hc : cells (n + 1) = 4 * cells n := rfl
    have hs : side (n + 1) = 2 * side n := rfl
    rw [hs] at hx hy
    rw [hc, xy2d]
    by_cases h1 : x < side n <;> by_cases h2 : y < side n <;> simp only [h1, h2, if_true, if_false]
    · have := xy2d_lt n y x h2 h1; omega
    · have := xy2d_lt n x (y - side n) h1 (by omega); omega
    · have := xy2d_lt n (side n - 1 - y) (side n - 1 - (x - side n)) (by omega) (by omega); omega
    · have := xy2d_lt n (x - side n) (y - side n) (by omega) (by omega); omega

/-- Round trip, cell side: the index of a cell names that cell. -/
theorem d2xy_xy2d : ∀ n x y, x < side n → y < side n → d2xy n (xy2d n x y) = (x, y)
  | 0, x, y, hx, hy => by
    simp only [side] at hx hy
    simp only [d2xy, Prod.mk.injEq]; omega
  | n + 1, x, y, hx, hy => by
    have hs : side (n + 1) = 2 * side n := rfl
    rw [hs] at hx hy
    rw [xy2d]
    by_cases h1 : x < side n <;> by_cases h2 : y < side n <;> simp only [h1, h2, if_true, if_false]
    · rw [(d2xy_quarters n).1 _ (xy2d_lt n y x h2 h1), d2xy_xy2d n y x h2 h1]
    · have hl := xy2d_lt n x (y - side n) h1 (by omega)
      rw [(d2xy_quarters n).2.1 (cells n + xy2d n x (y - side n)) (by omega) (by omega), Nat.add_sub_cancel_left,
        d2xy_xy2d n x (y - side n) h1 (by omega)]
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    · have hl := xy2d_lt n (side n - 1 - y) (side n - 1 - (x - side n)) (by omega) (by omega)
      rw [(d2xy_quarters n).2.2.2 (3 * cells n + xy2d n (side n - 1 - y) (side n - 1 - (x - side n))) (by omega),
        Nat.add_sub_cancel_left,
        d2xy_xy2d n (side n - 1 - y) (side n - 1 - (x - side n)) (by omega) (by omega)]
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    · have hl := xy2d_lt n (x - side n) (y - side n) (by omega) (by omega)
      rw [(d2xy_quarters n).2.2.1 (2 * cells n + xy2d n (x - side n) (y - side n)) (by omega) (by omega),
        Nat.add_sub_cancel_left,
        d2xy_xy2d n (x - side n) (y - side n) (by omega) (by omega)]
      simp only [Prod.mk.injEq, true_and, and_true]; omega

/-- Round trip, index side: the cell of an index has that index. -/
theorem xy2d_d2xy : ∀ n d, d < cells n → xy2d n (d2xy n d).1 (d2xy n d).2 = d
  | 0, d, h => by simp only [cells] at h; simp only [xy2d]; omega
  | n + 1, d, h => by
    have hc : cells (n + 1) = 4 * cells n := rfl
    rw [hc] at h
    by_cases h1 : d < cells n
    · obtain ⟨a, b⟩ := d2xy_lt n d h1
      rw [(d2xy_quarters n).1 d h1, xy2d, if_pos b, if_pos a, xy2d_d2xy n d h1]
    by_cases h2 : d < 2 * cells n
    · have hr : d - cells n < cells n := by omega
      obtain ⟨a, b⟩ := d2xy_lt n _ hr
      rw [(d2xy_quarters n).2.1 d (by omega) h2, xy2d, if_pos a, if_neg (by omega), Nat.add_sub_cancel,
        xy2d_d2xy n _ hr]
      omega
    by_cases h3 : d < 3 * cells n
    · have hr : d - 2 * cells n < cells n := by omega
      obtain ⟨a, b⟩ := d2xy_lt n _ hr
      rw [(d2xy_quarters n).2.2.1 d (by omega) h3, xy2d, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel,
        Nat.add_sub_cancel, xy2d_d2xy n _ hr]
      omega
    · have hr : d - 3 * cells n < cells n := by omega
      obtain ⟨a, b⟩ := d2xy_lt n _ hr
      rw [(d2xy_quarters n).2.2.2 d (by omega), xy2d, if_neg (by omega), if_pos (by omega)]
      have e1 : side n - 1 - (side n - 1 - (d2xy n (d - 3 * cells n)).1) = (d2xy n (d - 3 * cells n)).1 := by
        omega
      have e2 : side n - 1 - (side n + (side n - 1 - (d2xy n (d - 3 * cells n)).2) - side n) =
          (d2xy n (d - 3 * cells n)).2 := by omega
      dsimp only
      rw [e1, e2, xy2d_d2xy n _ hr]
      omega

/-- The curve starts at the origin. -/
theorem d2xy_first : ∀ n, d2xy n 0 = (0, 0)
  | 0 => rfl
  | n + 1 => by rw [(d2xy_quarters n).1 0 ((grid_pos n).2), d2xy_first n]

/-- The curve ends at the far corner of the first axis. -/
theorem d2xy_last : ∀ n, d2xy n (cells n - 1) = (side n - 1, 0)
  | 0 => rfl
  | n + 1 => by
    have hc : cells (n + 1) = 4 * cells n := rfl
    have hs : side (n + 1) = 2 * side n := rfl
    have hp := (grid_pos n).2
    have hq := (grid_pos n).1
    rw [hc, hs, (d2xy_quarters n).2.2.2 _ (by omega)]
    have e : 4 * cells n - 1 - 3 * cells n = cells n - 1 := by omega
    rw [e, d2xy_last n]
    simp only [Prod.mk.injEq, true_and, and_true]; omega

/-- Locality: consecutive indices name 4-adjacent cells (Manhattan distance 1). -/
theorem d2xy_adjacent : ∀ n d, d + 1 < cells n → manhattan (d2xy n d) (d2xy n (d + 1)) = 1
  | 0, d, h => by simp only [cells] at h; omega
  | n + 1, d, h => by
    have hc : cells (n + 1) = 4 * cells n := rfl
    have hp := (grid_pos n).2
    have hq := (grid_pos n).1
    rw [hc] at h
    simp only [manhattan]
    by_cases h1 : d + 1 < cells n
    · have ih := d2xy_adjacent n d h1
      simp only [manhattan] at ih
      rw [(d2xy_quarters n).1 d (by omega), (d2xy_quarters n).1 (d + 1) h1]; omega
    by_cases e1 : d + 1 = cells n
    · rw [(d2xy_quarters n).1 d (by omega), (d2xy_quarters n).2.1 (d + 1) (by omega) (by omega)]
      have ed : d = cells n - 1 := by omega
      have ez : d + 1 - cells n = 0 := by omega
      rw [ez, d2xy_first, ed, d2xy_last]; simp only; omega
    by_cases h2 : d + 1 < 2 * cells n
    · have ih := d2xy_adjacent n (d - cells n) (by omega)
      simp only [manhattan] at ih
      have es : d + 1 - cells n = d - cells n + 1 := by omega
      rw [(d2xy_quarters n).2.1 d (by omega) (by omega), (d2xy_quarters n).2.1 (d + 1) (by omega) h2, es]; omega
    by_cases e2 : d + 1 = 2 * cells n
    · rw [(d2xy_quarters n).2.1 d (by omega) (by omega), (d2xy_quarters n).2.2.1 (d + 1) (by omega) (by omega)]
      have ed : d - cells n = cells n - 1 := by omega
      have ez : d + 1 - 2 * cells n = 0 := by omega
      rw [ez, d2xy_first, ed, d2xy_last]; simp only; omega
    by_cases h3 : d + 1 < 3 * cells n
    · have ih := d2xy_adjacent n (d - 2 * cells n) (by omega)
      simp only [manhattan] at ih
      have es : d + 1 - 2 * cells n = d - 2 * cells n + 1 := by omega
      rw [(d2xy_quarters n).2.2.1 d (by omega) (by omega), (d2xy_quarters n).2.2.1 (d + 1) (by omega) h3, es]; omega
    by_cases e3 : d + 1 = 3 * cells n
    · rw [(d2xy_quarters n).2.2.1 d (by omega) (by omega), (d2xy_quarters n).2.2.2 (d + 1) (by omega)]
      have ed : d - 2 * cells n = cells n - 1 := by omega
      have ez : d + 1 - 3 * cells n = 0 := by omega
      rw [ez, d2xy_first, ed, d2xy_last]; simp only; omega
    · have ih := d2xy_adjacent n (d - 3 * cells n) (by omega)
      simp only [manhattan] at ih
      obtain ⟨a, b⟩ := d2xy_lt n (d - 3 * cells n) (by omega)
      have es : d + 1 - 3 * cells n = d - 3 * cells n + 1 := by omega
      obtain ⟨a', b'⟩ := d2xy_lt n (d - 3 * cells n + 1) (by omega)
      rw [(d2xy_quarters n).2.2.2 d (by omega), (d2xy_quarters n).2.2.2 (d + 1) (by omega), es]; omega

/-- Checked index to cell: an index outside the grid is refused (`none`), never sent to the origin. -/
def d2xyChecked (n d : Nat) : Option (Nat × Nat) :=
  if d < cells n then some (d2xy n d) else none

/-- Checked cell to index: a cell outside the grid is refused (`none`). -/
def xy2dChecked (n x y : Nat) : Option Nat :=
  if x < side n ∧ y < side n then some (xy2d n x y) else none

theorem d2xyChecked_refuses (n d : Nat) : d2xyChecked n d = none ↔ cells n ≤ d := by
  unfold d2xyChecked
  split <;> simp <;> omega

theorem xy2dChecked_refuses (n x y : Nat) :
    xy2dChecked n x y = none ↔ side n ≤ x ∨ side n ≤ y := by
  unfold xy2dChecked
  split <;> simp <;> omega

-- ================================================================
-- SECTION 5: the persist key over the curve
-- ================================================================

/-- Mixed grid hash of the runtime: the hash xor its upper half-word. -/
def persistGridMix (grid : Nat) : Nat := Nat.xor grid (grid >>> 16)

/-- Persist key: the sequence number and the mixed grid hash reduced onto the order-`bits` grid, indexed by the
curve (umst-urge `persist_hilbert_index`). -/
def persistKey (bits ucrs gridMix : Nat) : Nat :=
  xy2d bits (ucrs % side bits) (gridMix % side bits)

/-- The key decodes to the reduced coordinates (persist_key.decodes). -/
theorem persistKey_decodes (bits ucrs gridMix : Nat) :
    d2xy bits (persistKey bits ucrs gridMix) = (ucrs % side bits, gridMix % side bits) :=
  d2xy_xy2d bits _ _ (Nat.mod_lt _ (grid_pos bits).1) (Nat.mod_lt _ (grid_pos bits).1)

/-- Two sequence numbers one side apart share a key (persist_key.collides): the key is not injective in the
sequence number, so a store keyed by it alone would merge two snapshots. -/
theorem persistKey_collides (bits ucrs gridMix : Nat) :
    ucrs ≠ ucrs + side bits ∧ persistKey bits ucrs gridMix = persistKey bits (ucrs + side bits) gridMix := by
  have := (grid_pos bits).1
  refine ⟨by omega, ?_⟩
  simp only [persistKey, Nat.add_mod_right]

/-- Persist index of a snapshot: the key of its sequence number and mixed grid hash at order . -/
def computePersistHilbertIndex (ucrs grid bits : Nat) : PersistHilbertIndex :=
  { raw := persistKey bits ucrs (persistGridMix grid), bits := bits }

end UMST.Urge.HilbertPersist
