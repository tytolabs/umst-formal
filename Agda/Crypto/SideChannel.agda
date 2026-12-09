-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- UMST — Agda twin of Lean/Crypto/SideChannel.lean (FORMAL-CRYPTO-NO-VACUOUS-STATEMENT; DRAFT on wip/pq-fable).
-- Amplitudes are exact rationals here (Lean states them over ℝ; the bound is the same inequality at a rational value).
module Crypto.SideChannel where

open import Data.Rational using (ℚ; _≤_; 1ℚ)
open import Crypto.CryptoHypothesis using (Record′)

record Spec : Set₁ where
  field
    Channel                : Set
    AttackerObservation    : Channel → Set
    amplitude-bound        : (c : Channel) → AttackerObservation c → ℚ
    amplitude-bound-le-one : (c : Channel) (obs : AttackerObservation c) → amplitude-bound c obs ≤ 1ℚ
    bridge                 : Record′

-- **crypto.side_channel.from_hypothesis**
UpperBound : (S : Spec) (c : Spec.Channel S) (obs : Spec.AttackerObservation S c) → Spec.amplitude-bound S c obs ≤ 1ℚ
UpperBound S = Spec.amplitude-bound-le-one S
