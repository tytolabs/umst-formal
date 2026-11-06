-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: MIT
/-
  UMST-Formal — Memory tier disjointness (L-M3 parallel to §14bis.f-M-2 / M-3 3-tier ADT).

  `MemoryTier.PairwiseDisjoint` is the generalized 3-way statement; full proof: §14bis.h-L-M3.
  `in_shared_tier`, `promotes` and `operator_attested_promotion_from_local` are real predicates over the tier tags and
  the promotion edges; `local_shared_disjoint_under_promotion` is proved from them (name kept for `THEOREM_ALLOWLIST.txt`).
  Twins: Coq/Memory/TierDisjoint.v, Agda/Memory/TierDisjoint.agda, Haskell/UMST/Memory/TierDisjoint.hs.
-/

import Mathlib.Data.Set.Basic

namespace Memory

/-- 3-tier ADT (parallel to Rust `MemoryTier` after M-3 rename-fed). -/
inductive MemoryTier where
  | ephemeral
  | device
  | federated

/-- Memory entry carrying its tier tag — each entry belongs to exactly one tier. -/
structure MemoryEntry where
  tier : MemoryTier
  payload : Unit

/-- Tier membership: an entry belongs to tier `t` iff its tag matches. -/
def entries (t : MemoryTier) : Set MemoryEntry := { e | e.tier = t }

/-- The shared tier holds the entries tagged federated. -/
def in_shared_tier (e : MemoryEntry) : Prop := e.tier = MemoryTier.federated

/-- The promotion edge from a tier to a tier, given the operator attestation: an ephemeral entry persists to the
device tier, a device entry federates only under the attestation, and every other pair has no edge. -/
def promotes : MemoryTier → Bool → MemoryTier → Bool
  | .ephemeral, _, .device => true
  | .device, true, .federated => true
  | _, _, _ => false

/-- A device entry reaches the shared tier only through an operator-attested promotion. -/
def operator_attested_promotion_from_local (e : MemoryEntry) : Prop :=
  e.tier = MemoryTier.device ∧ promotes MemoryTier.device true MemoryTier.federated = true

namespace MemoryTier

/--
Pairwise disjointness of tier entry-sets (M-Q16 / GMD-4 generalization).
Proved: if `a ≠ b` and `e.tier = a` and `e.tier = b`, then `a = b` — contradiction.
-/
theorem PairwiseDisjoint (a b : MemoryTier) (hab : a ≠ b) :
    entries a ∩ entries b = ∅ := by
  ext e
  simp [entries, Set.mem_empty_iff_false, Set.mem_inter_iff]
  intro ha hb
  exact absurd (ha.symm.trans hb) hab

end MemoryTier

/-- A federated entry is not in the device tier: the shared tier and the device tier share no entry. -/
theorem local_shared_disjoint_under_promotion :
    ∀ e : MemoryEntry, in_shared_tier e → e ∉ entries MemoryTier.device := by
  intro e h hd
  simp only [in_shared_tier, entries, Set.mem_setOf_eq] at h hd
  rw [h] at hd
  exact MemoryTier.noConfusion hd

/-- An ephemeral entry has no edge to the federated tier, attested or not. -/
theorem ephemeral_federated_refused (a : Bool) :
    promotes MemoryTier.ephemeral a MemoryTier.federated = false := by
  cases a <;> rfl

/-- A device entry has no edge to the federated tier without the attestation. -/
theorem device_federated_needs_attestation :
    promotes MemoryTier.device false MemoryTier.federated = false := rfl

/-- The attested device entry has the edge, so the restated predicate is inhabited. -/
theorem operator_attested_promotion_inhabited (e : MemoryEntry) (h : e.tier = MemoryTier.device) :
    operator_attested_promotion_from_local e := ⟨h, rfl⟩

end Memory
