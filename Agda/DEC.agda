-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-# OPTIONS --safe #-}

module DEC where

open import Data.Rational using (ℚ; _+_; _-_; _*_; -_; 0ℚ)
open import Data.Rational.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open +-*-Solver

dec-dd-zero-triangle : ∀ x0 x1 x2 → (x1 - x0) + (x2 - x1) - (x2 - x0) ≡ 0ℚ
dec-dd-zero-triangle x0 x1 x2 =
  solve 3 (λ a b c → ((b :- a) :+ (c :- b)) :- (c :- a) := con 0ℚ) refl x0 x1 x2

dec-adjoint-identity :
  ∀ x0 x1 x2 j01 j12 j02 →
  (x1 - x0) * j01 + (x2 - x1) * j12 + (x2 - x0) * j02
  ≡ x0 * (- j01 - j02) + x1 * (j01 - j12) + x2 * (j12 + j02)
dec-adjoint-identity x0 x1 x2 j01 j12 j02 =
  solve 6 (λ a b c e1 e2 e3 →
    ((b :- a) :* e1 :+ (c :- b) :* e2) :+ (c :- a) :* e3
    := (a :* ((:- e1) :- e3) :+ b :* (e1 :- e2)) :+ c :* (e2 :+ e3))
    refl x0 x1 x2 j01 j12 j02

dec-closed-conservation : ∀ j01 j12 j02 → (- j01 - j02) + (j01 - j12) + (j12 + j02) ≡ 0ℚ
dec-closed-conservation j01 j12 j02 =
  solve 3 (λ e1 e2 e3 → (((:- e1) :- e3) :+ (e1 :- e2)) :+ (e2 :+ e3) := con 0ℚ) refl j01 j12 j02
