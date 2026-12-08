-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
------------------------------------------------------------------------
-- UrgeHilbertPersist — the two-dimensional Hilbert curve of order n over ℕ (twin of
-- Lean/Urge/HilbertPersist.lean and Coq/UrgeHilbertPersist.v; runtime umst-math manifold::hilbert).
--
-- Agda carries the side of the order-n grid as suc (top n), so side n ∸ 1 is top n by computation, and reads
-- the quarter of an index and the half of a coordinate through views (Quarter, Half) whose witnesses carry
-- the offset; the functions agree with the Lean and Coq definitions on the grid. Every statement holds for
-- every order n by induction:
--  * d2xy-lt, xy2d-lt: the curve maps the indices below 4^n onto the cells of the 2^n grid and back;
--  * d2xy-xy2d, xy2d-d2xy: the round trip in both directions;
--  * d2xy-first, d2xy-last: the curve runs from (0, 0) to (2^n − 1, 0);
--  * d2xy-adjacent: consecutive indices name cells at Manhattan distance 1;
--  * d2xyChecked-refuses, xy2dChecked-refuses: an index or a cell outside the grid is refused (nothing);
--  * persistKey-decodes, persistKey-collides: the persist key decodes to its reduced coordinates, and two
--    sequence numbers one side apart share a key.
------------------------------------------------------------------------

module UrgeHilbertPersist where

open import Data.Empty using (⊥-elim)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _<_; _≤_; _≥_; _<?_; z≤n; s≤s; _%_)
open import Data.Nat.DivMod using ([m+n]%n≡m%n; m%n<n)
open import Data.Nat.Properties
  using (m+n≮m; +-cancelˡ-≡; +-cancelˡ-<; +-monoʳ-<; +-monoˡ-<; m≤m+n; <-≤-trans; ≤-trans; m∸n≤m;
         m∸[m∸n]≡n; +-∸-assoc; m<m+n; m+[n∸m]≡n; <-irrefl; ≮⇒≥; <⇒≱; n∸n≡0; ≤-antisym; +-suc; +-comm;
         +-identityʳ; <⇒≤; n≤1+n)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)

------------------------------------------------------------------------
-- Grid sizes

-- Largest coordinate of the order-n grid, 2^n − 1.
top : ℕ → ℕ
top zero    = 0
top (suc n) = top n + suc (top n)

-- Side of the order-n grid, 2^n.
side : ℕ → ℕ
side n = suc (top n)

-- Number of cells of the order-n grid, 4^n.
cells : ℕ → ℕ
cells zero    = 1
cells (suc n) = cells n + (cells n + (cells n + cells n))

cells-pos : ∀ n → 0 < cells n
cells-pos zero    = s≤s z≤n
cells-pos (suc n) = <-≤-trans (cells-pos n) (m≤m+n _ _)

------------------------------------------------------------------------
-- Views

data Quarter (Q d : ℕ) : Set where
  q0 : d < Q → Quarter Q d
  q1 : ∀ r → r < Q → d ≡ Q + r → Quarter Q d
  q2 : ∀ r → r < Q → d ≡ Q + (Q + r) → Quarter Q d
  q3 : ∀ r → d ≡ Q + (Q + (Q + r)) → Quarter Q d

quarter : ∀ Q d → Quarter Q d
quarter Q d with d <? Q
... | yes h = q0 h
... | no h with d ∸ Q <? Q
...   | yes h1 = q1 (d ∸ Q) h1 (sym (m+[n∸m]≡n (≮⇒≥ h)))
...   | no h1 with (d ∸ Q) ∸ Q <? Q
...     | yes h2 = q2 ((d ∸ Q) ∸ Q) h2
                     (trans (sym (m+[n∸m]≡n (≮⇒≥ h))) (cong (Q +_) (sym (m+[n∸m]≡n (≮⇒≥ h1)))))
...     | no h2 = q3 (((d ∸ Q) ∸ Q) ∸ Q)
                     (trans (sym (m+[n∸m]≡n (≮⇒≥ h)))
                       (cong (Q +_) (trans (sym (m+[n∸m]≡n (≮⇒≥ h1)))
                         (cong (Q +_) (sym (m+[n∸m]≡n (≮⇒≥ h2)))))))

data Half (s x : ℕ) : Set where
  lo : x < s → Half s x
  hi : ∀ x′ → x ≡ s + x′ → Half s x

half : ∀ s x → Half s x
half s x with x <? s
... | yes h = lo h
... | no h  = hi (x ∸ s) (sym (m+[n∸m]≡n (≮⇒≥ h)))

------------------------------------------------------------------------
-- The curve

-- Index to cell (umst-math d2xy).
d2xy : ℕ → ℕ → ℕ × ℕ
d2xy zero    d = 0 , 0
d2xy (suc n) d with quarter (cells n) d
... | q0 _     = proj₂ (d2xy n d) , proj₁ (d2xy n d)
... | q1 r _ _ = proj₁ (d2xy n r) , proj₂ (d2xy n r) + side n
... | q2 r _ _ = proj₁ (d2xy n r) + side n , proj₂ (d2xy n r) + side n
... | q3 r _   = side n + (top n ∸ proj₂ (d2xy n r)) , top n ∸ proj₁ (d2xy n r)

-- Cell to index (umst-math xy2d).
xy2d : ℕ → ℕ → ℕ → ℕ
xy2d zero    x y = 0
xy2d (suc n) x y with half (side n) x | half (side n) y
... | lo _    | lo _    = xy2d n y x
... | lo _    | hi y′ _ = cells n + xy2d n x y′
... | hi x′ _ | lo _    = cells n + (cells n + (cells n + xy2d n (top n ∸ y) (top n ∸ x′)))
... | hi x′ _ | hi y′ _ = cells n + (cells n + xy2d n x′ y′)

-- Manhattan distance of two grid cells.
manhattan : ℕ × ℕ → ℕ × ℕ → ℕ
manhattan (a , b) (c , d) = (a ∸ c) + (c ∸ a) + ((b ∸ d) + (d ∸ b))

------------------------------------------------------------------------
-- The quarter equations

d2xy-q0 : ∀ n d → d < cells n → d2xy (suc n) d ≡ (proj₂ (d2xy n d) , proj₁ (d2xy n d))
d2xy-q0 n d h with quarter (cells n) d
... | q0 _ = refl
... | q1 r _ eq = ⊥-elim (m+n≮m (cells n) r (subst (_< cells n) eq h))
... | q2 r _ eq = ⊥-elim (m+n≮m (cells n) _ (subst (_< cells n) eq h))
... | q3 r eq   = ⊥-elim (m+n≮m (cells n) _ (subst (_< cells n) eq h))

d2xy-q1 : ∀ n r → r < cells n →
  d2xy (suc n) (cells n + r) ≡ (proj₁ (d2xy n r) , proj₂ (d2xy n r) + side n)
d2xy-q1 n r h with quarter (cells n) (cells n + r)
... | q0 h′ = ⊥-elim (m+n≮m (cells n) r h′)
... | q1 r′ _ eq rewrite +-cancelˡ-≡ (cells n) r r′ eq = refl
... | q2 r′ _ eq = ⊥-elim (m+n≮m (cells n) r′ (subst (_< cells n) (+-cancelˡ-≡ (cells n) r _ eq) h))
... | q3 r′ eq   = ⊥-elim (m+n≮m (cells n) _ (subst (_< cells n) (+-cancelˡ-≡ (cells n) r _ eq) h))

d2xy-q2 : ∀ n r → r < cells n →
  d2xy (suc n) (cells n + (cells n + r)) ≡ (proj₁ (d2xy n r) + side n , proj₂ (d2xy n r) + side n)
d2xy-q2 n r h with quarter (cells n) (cells n + (cells n + r))
... | q0 h′ = ⊥-elim (m+n≮m (cells n) _ h′)
... | q1 r′ h′ eq = ⊥-elim (m+n≮m (cells n) r (subst (_< cells n) (sym (+-cancelˡ-≡ (cells n) _ r′ eq)) h′))
... | q2 r′ _ eq rewrite +-cancelˡ-≡ (cells n) r r′ (+-cancelˡ-≡ (cells n) _ _ eq) = refl
... | q3 r′ eq   = ⊥-elim (m+n≮m (cells n) r′
                     (subst (_< cells n) (+-cancelˡ-≡ (cells n) r _ (+-cancelˡ-≡ (cells n) _ _ eq)) h))

d2xy-q3 : ∀ n r →
  d2xy (suc n) (cells n + (cells n + (cells n + r))) ≡
    (side n + (top n ∸ proj₂ (d2xy n r)) , top n ∸ proj₁ (d2xy n r))
d2xy-q3 n r with quarter (cells n) (cells n + (cells n + (cells n + r)))
... | q0 h′ = ⊥-elim (m+n≮m (cells n) _ h′)
... | q1 r′ h′ eq = ⊥-elim (m+n≮m (cells n) _ (subst (_< cells n) (sym (+-cancelˡ-≡ (cells n) _ r′ eq)) h′))
... | q2 r′ h′ eq = ⊥-elim (m+n≮m (cells n) r
                     (subst (_< cells n) (sym (+-cancelˡ-≡ (cells n) _ r′ (+-cancelˡ-≡ (cells n) _ _ eq))) h′))
... | q3 r′ eq rewrite +-cancelˡ-≡ (cells n) r r′ (+-cancelˡ-≡ (cells n) _ _ (+-cancelˡ-≡ (cells n) _ _ eq)) = refl

xy2d-lolo : ∀ n x y → x < side n → y < side n → xy2d (suc n) x y ≡ xy2d n y x
xy2d-lolo n x y hx hy with half (side n) x | half (side n) y
... | lo _ | lo _ = refl
... | lo _ | hi y′ eq = ⊥-elim (m+n≮m (side n) y′ (subst (_< side n) eq hy))
... | hi x′ eq | _ = ⊥-elim (m+n≮m (side n) x′ (subst (_< side n) eq hx))

xy2d-lohi : ∀ n x y′ → x < side n → xy2d (suc n) x (side n + y′) ≡ cells n + xy2d n x y′
xy2d-lohi n x y′ hx with half (side n) x | half (side n) (side n + y′)
... | lo _ | lo h = ⊥-elim (m+n≮m (side n) y′ h)
... | lo _ | hi y″ eq rewrite +-cancelˡ-≡ (side n) y′ y″ eq = refl
... | hi x′ eq | _ = ⊥-elim (m+n≮m (side n) x′ (subst (_< side n) eq hx))

xy2d-hilo : ∀ n x′ y → y < side n →
  xy2d (suc n) (side n + x′) y ≡ cells n + (cells n + (cells n + xy2d n (top n ∸ y) (top n ∸ x′)))
xy2d-hilo n x′ y hy with half (side n) (side n + x′) | half (side n) y
... | lo h | _ = ⊥-elim (m+n≮m (side n) x′ h)
... | hi x″ eq | lo _ rewrite +-cancelˡ-≡ (side n) x′ x″ eq = refl
... | hi x″ _ | hi y′ eq = ⊥-elim (m+n≮m (side n) y′ (subst (_< side n) eq hy))

xy2d-hihi : ∀ n x′ y′ → xy2d (suc n) (side n + x′) (side n + y′) ≡ cells n + (cells n + xy2d n x′ y′)
xy2d-hihi n x′ y′ with half (side n) (side n + x′) | half (side n) (side n + y′)
... | lo h | _ = ⊥-elim (m+n≮m (side n) x′ h)
... | hi _ _ | lo h = ⊥-elim (m+n≮m (side n) y′ h)
... | hi x″ ex | hi y″ ey rewrite +-cancelˡ-≡ (side n) x′ x″ ex | +-cancelˡ-≡ (side n) y′ y″ ey = refl

-- hilbert2.grid_pos
grid-pos : ∀ n → 0 < side n × 0 < cells n
grid-pos n = s≤s z≤n , cells-pos n

-- hilbert2.quarters (each quarter stated at its offset cells n + r)
d2xy-quarters : ∀ n →
  (∀ d → d < cells n → d2xy (suc n) d ≡ (proj₂ (d2xy n d) , proj₁ (d2xy n d))) ×
  (∀ r → r < cells n → d2xy (suc n) (cells n + r) ≡ (proj₁ (d2xy n r) , proj₂ (d2xy n r) + side n)) ×
  (∀ r → r < cells n →
     d2xy (suc n) (cells n + (cells n + r)) ≡ (proj₁ (d2xy n r) + side n , proj₂ (d2xy n r) + side n)) ×
  (∀ r → d2xy (suc n) (cells n + (cells n + (cells n + r))) ≡
     (side n + (top n ∸ proj₂ (d2xy n r)) , top n ∸ proj₁ (d2xy n r)))
d2xy-quarters n = d2xy-q0 n , d2xy-q1 n , d2xy-q2 n , d2xy-q3 n

------------------------------------------------------------------------
-- Arithmetic helpers

-- An offset below four quarters, past three of them, lies below one quarter.
cancel3 : ∀ Q r → Q + (Q + (Q + r)) < Q + (Q + (Q + Q)) → r < Q
cancel3 Q r h = +-cancelˡ-< Q r Q (+-cancelˡ-< Q _ _ (+-cancelˡ-< Q _ _ h))

-- A coordinate below the side is at most top.
lt-side : ∀ {n x} → x < side n → x ≤ top n
lt-side (s≤s h) = h

top∸<side : ∀ n x → top n ∸ x < side n
top∸<side n x = s≤s (m∸n≤m (top n) x)

-- One past the side: the upper half's offset is below the side.
upper-half : ∀ n x x′ → x < side n + side n → x ≡ side n + x′ → x′ < side n
upper-half n x x′ h eq = +-cancelˡ-< (side n) x′ (side n) (subst (_< side n + side n) eq h)

-- Shifted below the side doubles.
shift< : ∀ s a → a < s → a + s < s + s
shift< s a h = +-monoˡ-< s h

∸-suc : ∀ t x → suc x ≤ t → t ∸ x ≡ suc (t ∸ suc x)
∸-suc (suc t) zero    _       = refl
∸-suc (suc t) (suc x) (s≤s h) = ∸-suc t x h

------------------------------------------------------------------------
-- Bounds

-- hilbert2.d2xy_in_grid
d2xy-lt : ∀ n d → d < cells n → proj₁ (d2xy n d) < side n × proj₂ (d2xy n d) < side n
d2xy-lt-step : ∀ n d → d < cells (suc n) → Quarter (cells n) d →
  proj₁ (d2xy (suc n) d) < side (suc n) × proj₂ (d2xy (suc n) d) < side (suc n)

d2xy-lt zero d h = s≤s z≤n , s≤s z≤n
d2xy-lt (suc n) d h = d2xy-lt-step n d h (quarter (cells n) d)

d2xy-lt-step n d h (q0 h1) rewrite d2xy-q0 n d h1 =
  let (a , b) = d2xy-lt n d h1 in <-≤-trans b (m≤m+n _ _) , <-≤-trans a (m≤m+n _ _)
d2xy-lt-step n .(cells n + r) h (q1 r h1 refl) rewrite d2xy-q1 n r h1 =
  let (a , b) = d2xy-lt n r h1 in <-≤-trans a (m≤m+n _ _) , shift< (side n) _ b
d2xy-lt-step n .(cells n + (cells n + r)) h (q2 r h1 refl) rewrite d2xy-q2 n r h1 =
  let (a , b) = d2xy-lt n r h1 in shift< (side n) _ a , shift< (side n) _ b
d2xy-lt-step n .(cells n + (cells n + (cells n + r))) h (q3 r refl) rewrite d2xy-q3 n r =
  +-monoʳ-< (side n) (top∸<side n (proj₂ (d2xy n r))) , <-≤-trans (top∸<side n (proj₁ (d2xy n r))) (m≤m+n _ _)

-- hilbert2.xy2d_in_range
xy2d-lt : ∀ n x y → x < side n → y < side n → xy2d n x y < cells n
xy2d-lt-step : ∀ n x y → x < side (suc n) → y < side (suc n) → Half (side n) x → Half (side n) y →
  xy2d (suc n) x y < cells (suc n)

xy2d-lt zero x y hx hy = s≤s z≤n
xy2d-lt (suc n) x y hx hy = xy2d-lt-step n x y hx hy (half (side n) x) (half (side n) y)

xy2d-lt-step n x y hx hy (lo h1) (lo h2) rewrite xy2d-lolo n x y h1 h2 =
  <-≤-trans (xy2d-lt n y x h2 h1) (m≤m+n _ _)
xy2d-lt-step n x .(side n + y′) hx hy (lo h1) (hi y′ refl) rewrite xy2d-lohi n x y′ h1 =
  +-monoʳ-< (cells n) (<-≤-trans (xy2d-lt n x y′ h1 (upper-half n _ y′ hy refl)) (m≤m+n _ _))
xy2d-lt-step n .(side n + x′) y hx hy (hi x′ refl) (lo h2) rewrite xy2d-hilo n x′ y h2 =
  +-monoʳ-< (cells n) (+-monoʳ-< (cells n) (+-monoʳ-< (cells n)
    (xy2d-lt n (top n ∸ y) (top n ∸ x′) (top∸<side n y) (top∸<side n x′))))
xy2d-lt-step n .(side n + x′) .(side n + y′) hx hy (hi x′ refl) (hi y′ refl) rewrite xy2d-hihi n x′ y′ =
  +-monoʳ-< (cells n) (+-monoʳ-< (cells n)
    (<-≤-trans (xy2d-lt n x′ y′ (upper-half n _ x′ hx refl) (upper-half n _ y′ hy refl)) (m≤m+n _ _)))

------------------------------------------------------------------------
-- Round trips

-- hilbert2.round_trip_cell
d2xy-xy2d : ∀ n x y → x < side n → y < side n → d2xy n (xy2d n x y) ≡ (x , y)
d2xy-xy2d-step : ∀ n x y → x < side (suc n) → y < side (suc n) → Half (side n) x → Half (side n) y →
  d2xy (suc n) (xy2d (suc n) x y) ≡ (x , y)

d2xy-xy2d zero zero zero _ _ = refl
d2xy-xy2d zero (suc x) _ (s≤s ()) _
d2xy-xy2d zero zero (suc y) _ (s≤s ())
d2xy-xy2d (suc n) x y hx hy = d2xy-xy2d-step n x y hx hy (half (side n) x) (half (side n) y)

d2xy-xy2d-step n x y hx hy (lo h1) (lo h2)
  rewrite xy2d-lolo n x y h1 h2 | d2xy-q0 n (xy2d n y x) (xy2d-lt n y x h2 h1) | d2xy-xy2d n y x h2 h1 = refl
d2xy-xy2d-step n x .(side n + y′) hx hy (lo h1) (hi y′ refl)
  rewrite xy2d-lohi n x y′ h1
        | d2xy-q1 n (xy2d n x y′) (xy2d-lt n x y′ h1 (upper-half n _ y′ hy refl))
        | d2xy-xy2d n x y′ h1 (upper-half n _ y′ hy refl)
  = cong (x ,_) (+-comm y′ (side n))
d2xy-xy2d-step n .(side n + x′) y hx hy (hi x′ refl) (lo h2)
  rewrite xy2d-hilo n x′ y h2
        | d2xy-q3 n (xy2d n (top n ∸ y) (top n ∸ x′))
        | d2xy-xy2d n (top n ∸ y) (top n ∸ x′) (top∸<side n y) (top∸<side n x′)
        | m∸[m∸n]≡n (lt-side {n} (upper-half n _ x′ hx refl))
        | m∸[m∸n]≡n (lt-side {n} h2)
  = refl
d2xy-xy2d-step n .(side n + x′) .(side n + y′) hx hy (hi x′ refl) (hi y′ refl)
  rewrite xy2d-hihi n x′ y′
        | d2xy-q2 n (xy2d n x′ y′) (xy2d-lt n x′ y′ (upper-half n _ x′ hx refl) (upper-half n _ y′ hy refl))
        | d2xy-xy2d n x′ y′ (upper-half n _ x′ hx refl) (upper-half n _ y′ hy refl)
  = cong₂ _,_ (+-comm x′ (side n)) (+-comm y′ (side n))

-- hilbert2.round_trip_index
xy2d-d2xy : ∀ n d → d < cells n → xy2d n (proj₁ (d2xy n d)) (proj₂ (d2xy n d)) ≡ d
xy2d-d2xy-step : ∀ n d → d < cells (suc n) → Quarter (cells n) d →
  xy2d (suc n) (proj₁ (d2xy (suc n) d)) (proj₂ (d2xy (suc n) d)) ≡ d

xy2d-d2xy zero zero _ = refl
xy2d-d2xy zero (suc d) (s≤s ())
xy2d-d2xy (suc n) d h = xy2d-d2xy-step n d h (quarter (cells n) d)

xy2d-d2xy-step n d h (q0 h1) rewrite d2xy-q0 n d h1 =
  let (a , b) = d2xy-lt n d h1 in trans (xy2d-lolo n _ _ b a) (xy2d-d2xy n d h1)
xy2d-d2xy-step n .(cells n + r) h (q1 r h1 refl) rewrite d2xy-q1 n r h1 =
  let (a , b) = d2xy-lt n r h1 in
  trans (cong (xy2d (suc n) (proj₁ (d2xy n r))) (+-comm (proj₂ (d2xy n r)) (side n)))
    (trans (xy2d-lohi n _ _ a) (cong (cells n +_) (xy2d-d2xy n r h1)))
xy2d-d2xy-step n .(cells n + (cells n + r)) h (q2 r h1 refl) rewrite d2xy-q2 n r h1 =
  trans (cong₂ (xy2d (suc n)) (+-comm (proj₁ (d2xy n r)) (side n)) (+-comm (proj₂ (d2xy n r)) (side n)))
    (trans (xy2d-hihi n _ _) (cong (λ e → cells n + (cells n + e)) (xy2d-d2xy n r h1)))
xy2d-d2xy-step n .(cells n + (cells n + (cells n + r))) h (q3 r refl) rewrite d2xy-q3 n r =
  let hr = cancel3 (cells n) r h
      (a , b) = d2xy-lt n r hr in
  trans (xy2d-hilo n (top n ∸ proj₂ (d2xy n r)) (top n ∸ proj₁ (d2xy n r)) (top∸<side n (proj₁ (d2xy n r))))
    (cong (λ e → cells n + (cells n + (cells n + e)))
      (trans (cong₂ (xy2d n) (m∸[m∸n]≡n (lt-side {n} a)) (m∸[m∸n]≡n (lt-side {n} b)))
        (xy2d-d2xy n r hr)))

------------------------------------------------------------------------
-- Ends of the curve

-- hilbert2.curve_first
d2xy-first : ∀ n → d2xy n 0 ≡ (0 , 0)
d2xy-first zero = refl
d2xy-first (suc n) rewrite d2xy-q0 n 0 (cells-pos n) | d2xy-first n = refl

-- The last index of four quarters is three quarters past the last index of one.
last-split : ∀ Q → 0 < Q → Q + (Q + (Q + Q)) ∸ 1 ≡ Q + (Q + (Q + (Q ∸ 1)))
last-split Q h =
  trans (+-∸-assoc Q (≤-trans h (m≤m+n Q _)))
    (cong (Q +_) (trans (+-∸-assoc Q (≤-trans h (m≤m+n Q _))) (cong (Q +_) (+-∸-assoc Q h))))

-- hilbert2.curve_last
d2xy-last : ∀ n → d2xy n (cells n ∸ 1) ≡ (side n ∸ 1 , 0)
d2xy-last zero = refl
d2xy-last (suc n) rewrite last-split (cells n) (cells-pos n) | d2xy-q3 n (cells n ∸ 1) | d2xy-last n
                        | n∸n≡0 (top n) =
  cong (_, 0) (sym (+-suc (top n) (top n)))

------------------------------------------------------------------------
-- Locality

-- Two cells one step apart along an axis.
data Adj : ℕ × ℕ → ℕ × ℕ → Set where
  right : ∀ x y → Adj (x , y) (suc x , y)
  left  : ∀ x y → Adj (suc x , y) (x , y)
  up    : ∀ x y → Adj (x , y) (x , suc y)
  down  : ∀ x y → Adj (x , suc y) (x , y)

adj-swap : ∀ {p q} → Adj p q → Adj (proj₂ p , proj₁ p) (proj₂ q , proj₁ q)
adj-swap (right x y) = up y x
adj-swap (left x y)  = down y x
adj-swap (up x y)    = right y x
adj-swap (down x y)  = left y x

adj-shift-y : ∀ b {p q} → Adj p q → Adj (proj₁ p , proj₂ p + b) (proj₁ q , proj₂ q + b)
adj-shift-y b (right x y) = right x (y + b)
adj-shift-y b (left x y)  = left x (y + b)
adj-shift-y b (up x y)    = up x (y + b)
adj-shift-y b (down x y)  = down x (y + b)

adj-shift-xy : ∀ b {p q} → Adj p q → Adj (proj₁ p + b , proj₂ p + b) (proj₁ q + b , proj₂ q + b)
adj-shift-xy b (right x y) = right (x + b) (y + b)
adj-shift-xy b (left x y)  = left (x + b) (y + b)
adj-shift-xy b (up x y)    = up (x + b) (y + b)
adj-shift-xy b (down x y)  = down (x + b) (y + b)

-- The reflection of quadrant 3 keeps adjacency for cells at most t on both axes.
adj-reflect : ∀ s t {p q} → proj₁ p ≤ t → proj₂ p ≤ t → proj₁ q ≤ t → proj₂ q ≤ t → Adj p q →
  Adj (s + (t ∸ proj₂ p) , t ∸ proj₁ p) (s + (t ∸ proj₂ q) , t ∸ proj₁ q)
adj-reflect s t _ _ hq₁ _ (right x y) =
  subst (λ z → Adj (s + (t ∸ y) , z) (s + (t ∸ y) , t ∸ suc x)) (sym (∸-suc t x hq₁))
    (down (s + (t ∸ y)) (t ∸ suc x))
adj-reflect s t hp₁ _ _ _ (left x y) =
  subst (λ z → Adj (s + (t ∸ y) , t ∸ suc x) (s + (t ∸ y) , z)) (sym (∸-suc t x hp₁))
    (up (s + (t ∸ y)) (t ∸ suc x))
adj-reflect s t _ _ _ hq₂ (up x y) =
  subst (λ z → Adj (z , t ∸ x) (s + (t ∸ suc y) , t ∸ x))
    (sym (trans (cong (s +_) (∸-suc t y hq₂)) (+-suc s (t ∸ suc y))))
    (left (s + (t ∸ suc y)) (t ∸ x))
adj-reflect s t _ hp₂ _ _ (down x y) =
  subst (λ z → Adj (s + (t ∸ suc y) , t ∸ x) (z , t ∸ x))
    (sym (trans (cong (s +_) (∸-suc t y hp₂)) (+-suc s (t ∸ suc y))))
    (right (s + (t ∸ suc y)) (t ∸ x))

x∸sx : ∀ x → x ∸ suc x ≡ 0
x∸sx zero    = refl
x∸sx (suc x) = x∸sx x

sx∸x : ∀ x → suc x ∸ x ≡ 1
sx∸x zero    = refl
sx∸x (suc x) = sx∸x x

adj-manhattan : ∀ {p q} → Adj p q → manhattan p q ≡ 1
adj-manhattan (right x y) rewrite x∸sx x | sx∸x x | n∸n≡0 y = refl
adj-manhattan (left x y)  rewrite x∸sx x | sx∸x x | n∸n≡0 y = refl
adj-manhattan (up x y)    rewrite x∸sx y | sx∸x y | n∸n≡0 x = refl
adj-manhattan (down x y)  rewrite x∸sx y | sx∸x y | n∸n≡0 x = refl

adjacent : ∀ n d → suc d < cells n → Adj (d2xy n d) (d2xy n (suc d))
adjacent-step : ∀ n d → suc d < cells (suc n) → Quarter (cells n) d →
  Adj (d2xy (suc n) d) (d2xy (suc n) (suc d))

adj0 : ∀ n d → d < cells n → Dec (suc d < cells n) → Adj (d2xy (suc n) d) (d2xy (suc n) (suc d))
adj1 : ∀ n r → r < cells n → Dec (suc r < cells n) →
  Adj (d2xy (suc n) (cells n + r)) (d2xy (suc n) (suc (cells n + r)))
adj2 : ∀ n r → r < cells n → Dec (suc r < cells n) →
  Adj (d2xy (suc n) (cells n + (cells n + r))) (d2xy (suc n) (suc (cells n + (cells n + r))))
adj3 : ∀ n r → suc (cells n + (cells n + (cells n + r))) < cells (suc n) →
  Adj (d2xy (suc n) (cells n + (cells n + (cells n + r)))) (d2xy (suc n) (suc (cells n + (cells n + (cells n + r)))))

adjacent zero d (s≤s ())
adjacent (suc n) d h = adjacent-step n d h (quarter (cells n) d)

adjacent-step n d h (q0 h1) = adj0 n d h1 (suc d <? cells n)
adjacent-step n .(cells n + r) h (q1 r h1 refl) = adj1 n r h1 (suc r <? cells n)
adjacent-step n .(cells n + (cells n + r)) h (q2 r h1 refl) = adj2 n r h1 (suc r <? cells n)
adjacent-step n .(cells n + (cells n + (cells n + r))) h (q3 r refl) = adj3 n r h

adj0 n d h1 (yes h2) = subst₂ Adj (sym (d2xy-q0 n d h1)) (sym (d2xy-q0 n (suc d) h2)) (adj-swap (adjacent n d h2))
adj0 n d h1 (no h2) =
  let e : suc d ≡ cells n
      e = ≤-antisym h1 (≮⇒≥ h2)
      eA : d2xy (suc n) d ≡ (0 , top n)
      eA = trans (d2xy-q0 n d h1)
             (cong (λ p → proj₂ p , proj₁ p) (trans (cong (λ z → d2xy n (z ∸ 1)) e) (d2xy-last n)))
      eB : d2xy (suc n) (suc d) ≡ (0 , suc (top n))
      eB = trans (cong (d2xy (suc n)) (trans e (sym (+-identityʳ (cells n)))))
             (trans (d2xy-q1 n 0 (cells-pos n)) (cong (λ p → proj₁ p , proj₂ p + side n) (d2xy-first n)))
  in subst₂ Adj (sym eA) (sym eB) (up 0 (top n))
adj1 n r h1 (yes h2) =
  subst₂ Adj (sym (d2xy-q1 n r h1))
    (sym (trans (cong (d2xy (suc n)) (sym (+-suc (cells n) r))) (d2xy-q1 n (suc r) h2)))
    (adj-shift-y (side n) (adjacent n r h2))
adj1 n r h1 (no h2) =
  let e : suc r ≡ cells n
      e = ≤-antisym h1 (≮⇒≥ h2)
      eA : d2xy (suc n) (cells n + r) ≡ (top n , side n)
      eA = trans (d2xy-q1 n r h1)
             (cong (λ p → proj₁ p , proj₂ p + side n) (trans (cong (λ z → d2xy n (z ∸ 1)) e) (d2xy-last n)))
      eB : d2xy (suc n) (suc (cells n + r)) ≡ (suc (top n) , side n)
      eB = trans (cong (d2xy (suc n))
                   (trans (sym (+-suc (cells n) r)) (cong (cells n +_) (trans e (sym (+-identityʳ (cells n)))))))
             (trans (d2xy-q2 n 0 (cells-pos n))
               (cong (λ p → proj₁ p + side n , proj₂ p + side n) (d2xy-first n)))
  in subst₂ Adj (sym eA) (sym eB) (right (top n) (side n))
adj2 n r h1 (yes h2) =
  subst₂ Adj (sym (d2xy-q2 n r h1))
    (sym (trans (cong (d2xy (suc n))
                  (sym (trans (cong (cells n +_) (+-suc (cells n) r)) (+-suc (cells n) (cells n + r)))))
               (d2xy-q2 n (suc r) h2)))
    (adj-shift-xy (side n) (adjacent n r h2))
adj2 n r h1 (no h2) =
  let e : suc r ≡ cells n
      e = ≤-antisym h1 (≮⇒≥ h2)
      eA : d2xy (suc n) (cells n + (cells n + r)) ≡ (top n + side n , side n)
      eA = trans (d2xy-q2 n r h1)
             (cong (λ p → proj₁ p + side n , proj₂ p + side n)
               (trans (cong (λ z → d2xy n (z ∸ 1)) e) (d2xy-last n)))
      eB : d2xy (suc n) (suc (cells n + (cells n + r))) ≡ (side n + top n , top n)
      eB = trans (cong (d2xy (suc n))
                   (trans (sym (trans (cong (cells n +_) (+-suc (cells n) r)) (+-suc (cells n) (cells n + r))))
                     (cong (λ z → cells n + (cells n + z)) (trans e (sym (+-identityʳ (cells n)))))))
             (trans (d2xy-q3 n 0)
               (cong (λ p → side n + (top n ∸ proj₂ p) , top n ∸ proj₁ p) (d2xy-first n)))
  in subst₂ Adj (sym eA) (sym eB)
       (subst (λ z → Adj (top n + side n , side n) (z , top n)) (+-comm (top n) (side n))
         (down (top n + side n) (top n)))
adj3 n r h =
  let Q = cells n
      es : Q + (Q + (Q + suc r)) ≡ suc (Q + (Q + (Q + r)))
      es = trans (cong (Q +_) (trans (cong (Q +_) (+-suc Q r)) (+-suc Q (Q + r)))) (+-suc Q (Q + (Q + r)))
      hr′ : suc r < Q
      hr′ = cancel3 Q (suc r) (subst (_< cells (suc n)) (sym es) h)
      hr : r < Q
      hr = <⇒≤ hr′
      (a , b) = d2xy-lt n r hr
      (a′ , b′) = d2xy-lt n (suc r) hr′
  in subst₂ Adj (sym (d2xy-q3 n r)) (sym (trans (cong (d2xy (suc n)) (sym es)) (d2xy-q3 n (suc r))))
       (adj-reflect (side n) (top n) (lt-side {n} a) (lt-side {n} b) (lt-side {n} a′) (lt-side {n} b′)
         (adjacent n r hr′))

-- hilbert2.locality
d2xy-adjacent : ∀ n d → suc d < cells n → manhattan (d2xy n d) (d2xy n (suc d)) ≡ 1
d2xy-adjacent n d h = adj-manhattan (adjacent n d h)

------------------------------------------------------------------------
-- Refusal outside the grid

-- Checked index to cell: an index outside the grid is refused (nothing), never sent to the origin.
d2xyChecked : ℕ → ℕ → Maybe (ℕ × ℕ)
d2xyChecked n d with d <? cells n
... | yes _ = just (d2xy n d)
... | no _  = nothing

-- Checked cell to index: a cell outside the grid is refused (nothing).
xy2dChecked : ℕ → ℕ → ℕ → Maybe ℕ
xy2dChecked n x y with x <? side n | y <? side n
... | yes _ | yes _ = just (xy2d n x y)
... | yes _ | no _  = nothing
... | no _  | _     = nothing

-- hilbert2.d2xy_refuses
d2xyChecked-refuses : ∀ n d → (d2xyChecked n d ≡ nothing → cells n ≤ d) × (cells n ≤ d → d2xyChecked n d ≡ nothing)
d2xyChecked-refuses n d with d <? cells n
... | yes h = (λ ()) , (λ le → ⊥-elim (<⇒≱ h le))
... | no h  = (λ _ → ≮⇒≥ h) , (λ _ → refl)

-- hilbert2.xy2d_refuses
xy2dChecked-refuses : ∀ n x y →
  (xy2dChecked n x y ≡ nothing → side n ≤ x ⊎ side n ≤ y) × (side n ≤ x ⊎ side n ≤ y → xy2dChecked n x y ≡ nothing)
xy2dChecked-refuses n x y with x <? side n | y <? side n
... | yes hx | yes hy = (λ ()) , λ { (inj₁ le) → ⊥-elim (<⇒≱ hx le) ; (inj₂ le) → ⊥-elim (<⇒≱ hy le) }
... | yes hx | no hy  = (λ _ → inj₂ (≮⇒≥ hy)) , (λ _ → refl)
... | no hx  | _      = (λ _ → inj₁ (≮⇒≥ hx)) , (λ _ → refl)

------------------------------------------------------------------------
-- The persist key

-- The sequence number and the mixed grid hash reduced onto the order-bits grid, indexed by the curve.
persistKey : ℕ → ℕ → ℕ → ℕ
persistKey bits ucrs gridMix = xy2d bits (ucrs % side bits) (gridMix % side bits)

-- persist_key.decodes
persistKey-decodes : ∀ bits ucrs gridMix →
  d2xy bits (persistKey bits ucrs gridMix) ≡ (ucrs % side bits , gridMix % side bits)
persistKey-decodes bits ucrs gridMix =
  d2xy-xy2d bits _ _ (m%n<n ucrs (side bits)) (m%n<n gridMix (side bits))

-- persist_key.collides: two sequence numbers one side apart share a key.
persistKey-collides : ∀ bits ucrs gridMix →
  ucrs ≢ ucrs + side bits × persistKey bits ucrs gridMix ≡ persistKey bits (ucrs + side bits) gridMix
persistKey-collides bits ucrs gridMix =
  (λ e → <-irrefl e (m<m+n ucrs (s≤s z≤n))) ,
  cong (λ u → xy2d bits u (gridMix % side bits)) (sym ([m+n]%n≡m%n ucrs (side bits)))
