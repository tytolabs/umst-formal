-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: MIT
/-
  UMST-Formal — Federated merge-safety (L-M5 / GMD-8).

  Rust federated-memory promotion requires matching canonical id + theorem id + registry
  membership. This Lean layer states the corresponding merge-safe predicate and its
  decidable merge function with typed refusals on content-id and theorem-id mismatch
  (zero unproved obligations).
-/

namespace Memory
namespace Federation

/-- Minimal merge witness carrier (parallel to Rust `MergeObject` / `MemoryEntry` theorem-bound row). -/
structure MemoryEntry where
  memory_id : Nat
  /-- Theorem registry string (exact-match policy in Rust `THEOREM_REGISTRY`). -/
  theorem_id : String
  deriving DecidableEq, Repr

/--
Merge-safe predicate: same canonical content id and same theorem binding.
(GMD-8: federated rows that may be identified without attestation mismatch.)
-/
def mergeSafePred (e_A e_B : MemoryEntry) : Prop :=
  e_A.memory_id = e_B.memory_id ∧ e_A.theorem_id = e_B.theorem_id

theorem mergeSafePred_intro {e_A e_B : MemoryEntry}
    (hid : e_A.memory_id = e_B.memory_id)
    (hth : e_A.theorem_id = e_B.theorem_id) : mergeSafePred e_A e_B :=
  And.intro hid hth

/--
Main L-M5 theorem: matching ids, shared theorem-id parameter, and a registry-membership
hypothesis (Rust build-time static set) suffice for merge-safety.
-/
theorem MergeSafe
    (e_A e_B : MemoryEntry) (t : String)
    (h_id : e_A.memory_id = e_B.memory_id)
    (h_thm : e_A.theorem_id = t ∧ e_B.theorem_id = t)
    (_h_reg : True) :
    mergeSafePred e_A e_B := by
  refine mergeSafePred_intro h_id ?_
  exact h_thm.1.trans h_thm.2.symm

/-- Typed refusal reasons for federated merge (content id checked before theorem id). -/
inductive MergeRefusal where
  | contentIdMismatch
  | theoremIdMismatch
  deriving DecidableEq, Repr

/-- Total pure merge over `MemoryEntry`: `ok` iff `mergeSafePred` holds, else typed refusal. -/
def mergeEntries (e_A e_B : MemoryEntry) : Except MergeRefusal MemoryEntry :=
  if e_A.memory_id = e_B.memory_id then
    if e_A.theorem_id = e_B.theorem_id then
      Except.ok e_A
    else
      Except.error MergeRefusal.theoremIdMismatch
  else
    Except.error MergeRefusal.contentIdMismatch

theorem merge_ok (e_A e_B : MemoryEntry)
    (hid : e_A.memory_id = e_B.memory_id)
    (hth : e_A.theorem_id = e_B.theorem_id) :
    mergeEntries e_A e_B = Except.ok e_A := by
  simp [mergeEntries, hid, hth]

theorem merge_refuses_content_mismatch (e_A e_B : MemoryEntry)
    (hid : e_A.memory_id ≠ e_B.memory_id) :
    mergeEntries e_A e_B = Except.error MergeRefusal.contentIdMismatch := by
  simp [mergeEntries, hid]

theorem merge_refuses_theorem_mismatch (e_A e_B : MemoryEntry)
    (hid : e_A.memory_id = e_B.memory_id)
    (hth : e_A.theorem_id ≠ e_B.theorem_id) :
    mergeEntries e_A e_B = Except.error MergeRefusal.theoremIdMismatch := by
  simp [mergeEntries, hid, hth]

theorem mergeSafePred_iff (e_A e_B : MemoryEntry) :
    mergeSafePred e_A e_B ↔ (∃ e, mergeEntries e_A e_B = Except.ok e) := by
  unfold mergeSafePred
  constructor
  · intro ⟨hid, hth⟩
    exact ⟨e_A, merge_ok e_A e_B hid hth⟩
  · intro ⟨_, hok⟩
    unfold mergeEntries at hok
    by_cases hid : e_A.memory_id = e_B.memory_id
    · by_cases hth : e_A.theorem_id = e_B.theorem_id
      · exact ⟨hid, hth⟩
      · simp [hid, hth] at hok
    · simp [hid] at hok

end Federation
end Memory
