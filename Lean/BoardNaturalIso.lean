-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
/-
  BoardNaturalIso (FORMAL-BOARD-NATURAL-ISO):
  The board and the development are naturally isomorphic as instances of one
  finite typed schema on a keyed history, with `latest` as an idempotent
  projection, and for any encoding with a left inverse on a keyed record set:
    1. `natural_iso`: board view and development view are naturally isomorphic
       (mutual inverses commuting with schema-preserving map `mapView`).
    2. `latest_is_projection`: `latest (latest h) = latest h` (idempotent projection).
    3. `decode_encode_id`: `decode (encode x) = x`.
    4. `encode_decode_on_image`: for `y = encode x`, `encode (decode y) = y`.
    5. `edge_map_commutes`: for `edgeB b := encode (edgeA (decode b))`,
       `edgeB (encode x) = encode (edgeA x)`.

  Zero custom axioms.
-/

import Mathlib.Tactic

namespace UMST.BoardNaturalIso

/-- A finite typed schema instance over payload type `α` with key type `κ`. -/
structure SchemaInstance (κ α : Type*) where
  entries : List (κ × α)

/-- Functorial action of a payload map on a schema instance. -/
def mapEntries {κ α β : Type*} (f : α → β) (s : SchemaInstance κ α) : SchemaInstance κ β :=
  ⟨s.entries.map fun p => (p.1, f p.2)⟩

/-- Board view wrapper over a schema instance. -/
structure BoardView (κ α : Type*) where
  state : SchemaInstance κ α

/-- Development view wrapper over the same finite typed schema. -/
structure DevView (κ α : Type*) where
  state : SchemaInstance κ α

def toBoard {κ α : Type*} (d : DevView κ α) : BoardView κ α := ⟨d.state⟩
def toDev {κ α : Type*} (b : BoardView κ α) : DevView κ α := ⟨b.state⟩

def mapBoard {κ α β : Type*} (f : α → β) (b : BoardView κ α) : BoardView κ β :=
  ⟨mapEntries f b.state⟩

def mapDev {κ α β : Type*} (f : α → β) (d : DevView κ α) : DevView κ β :=
  ⟨mapEntries f d.state⟩

/-- **1. `board_natural_iso.natural_iso`**: `toBoard` and `toDev` form a natural isomorphism
    between `DevView κ` and `BoardView κ`. -/
theorem natural_iso {κ α β : Type*} (f : α → β) :
    (∀ d : DevView κ α, toDev (toBoard d) = d) ∧
    (∀ b : BoardView κ α, toBoard (toDev b) = b) ∧
    (∀ d : DevView κ α, toBoard (mapDev f d) = mapBoard f (toBoard d)) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- `latest` projects a history list onto its latest (most recent) entry, if any. -/
def latest {α : Type*} : List α → List α
  | [] => []
  | [x] => [x]
  | _ :: xs => latest xs

/-- **2. `board_natural_iso.latest_is_projection`**: `latest` is an idempotent projection
    (`latest (latest h) = latest h`). -/
theorem latest_is_projection {α : Type*} (h : List α) :
    latest (latest h) = latest h := by
  induction h with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simpa [latest] using ih

/-- An encoding `encode : A → B` with a left inverse `decode : B → A`. -/
structure LeftInvEncoding (A B : Type*) where
  encode : A → B
  decode : B → A
  leftInv : ∀ x, decode (encode x) = x

/-- **3. `board_natural_iso.decode_encode_id`**: `decode` after `encode` is the identity. -/
theorem decode_encode_id {A B : Type*} (E : LeftInvEncoding A B) (x : A) :
    E.decode (E.encode x) = x :=
  E.leftInv x

/-- **4. `board_natural_iso.encode_decode_on_image`**: `encode` after `decode` is the identity
    on the image of `encode`. -/
theorem encode_decode_on_image {A B : Type*} (E : LeftInvEncoding A B) {y : B}
    (hy : ∃ x, E.encode x = y) :
    E.encode (E.decode y) = y := by
  rcases hy with ⟨x, rfl⟩
  rw [E.leftInv x]

/-- Induced edge map on the encoded carrier `B`. -/
def inducedEdge {A B : Type*} (E : LeftInvEncoding A B) (edgeA : A → A) (b : B) : B :=
  E.encode (edgeA (E.decode b))

/-- **5. `board_natural_iso.edge_map_commutes`**: the induced edge map on `B` commutes
    with `encode`. -/
theorem edge_map_commutes {A B : Type*} (E : LeftInvEncoding A B) (edgeA : A → A) (x : A) :
    inducedEdge E edgeA (E.encode x) = E.encode (edgeA x) := by
  unfold inducedEdge
  rw [E.leftInv x]

end UMST.BoardNaturalIso
