-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- |
-- The two laws self-healing development rests on (FORMAL-DEFECT-CLASS-STAYS-GATED), computable; twin of
-- Lean/SelfHealingLaws.lean, Coq/SelfHealingLaws.v and Agda/SelfHealingLaws.agda. A defect class that a gate refuses
-- in every instance stays gated once the gate is composed into the admit gate: a history that grows by admitted
-- events from a history without an instance carries none (the safe set h = 0 is forward invariant), and a
-- recurrence after the gate refutes the gate's soundness. A repair that erases b bits spends at least
-- b kT ln2Lower ('UnfoldTermination.floorLower'); two repairs in sequence spend at least the sum of their floors.
-- test/SelfHealingProps.hs decides the laws on random gates, event streams and spends over exact rationals.
module SelfHealingLaws
  ( refusesClass
  , composedAdmit
  , defects
  , grow
  , repairsFloor
  ) where

import UnfoldTermination (floorLower)

-- | A gate refuses every instance of the defect class over a finite universe of events.
refusesClass :: [e] -> (e -> Bool) -> (e -> Bool) -> Bool
refusesClass universe g d = all (\e -> not (d e) || not (g e)) universe

-- | The admit gate with the class gate composed in: both gates must admit the event.
composedAdmit :: (e -> Bool) -> (e -> Bool) -> e -> Bool
composedAdmit base g e = base e && g e

-- | The instances of the class in a history: the value of h of the safe set h = 0.
defects :: (e -> Bool) -> [e] -> Int
defects d = length . filter d

-- | A history grown by a stream of events: an event enters when the composed gate admits it, and is dropped
-- otherwise. The admitted events, in order, follow the starting history.
grow :: (e -> Bool) -> (e -> Bool) -> [e] -> [e] -> [e]
grow base g start stream = start ++ filter (composedAdmit base g) stream

-- | The total floor of repairs in sequence at kT, each erasing the given number of bits: the sum of their floors.
repairsFloor :: Rational -> [Integer] -> Rational
repairsFloor kT = sum . map (floorLower kT)
