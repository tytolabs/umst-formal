-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
/-
  UMST-Formal: FreeEnergyLandscape.lean

  The category of free-energy landscapes over one environment. The environment fixes the heat bath (temperature)
  and the reference potential; a landscape is its free energy above that reference, in quanta of k_B·T. A morphism
  a → b carries the work in, the information cost (nats, each priced at k_B·T) and the dissipation, with the balance
  F_a + W + I = F_b + D. Dissipation is a natural number, so the balance is the one inequality ΔF ≤ W_in + k_B·T·I
  of the SecondLaw predicate (`hom_oneInequality`), and a morphism that would need negative dissipation has no term.

  Composition is the chaining lemma (costs add); identities cost nothing; the tensor sets two landscapes side by
  side over the shared environment (free energies and costs add) and is symmetric monoidal with the trivial system
  as unit. Categories of matter are predicates on morphisms; dual pairs are related by the opposite morphism.
  Regime: one environment at a fixed temperature, energies discretised in quanta of k_B·T; the category is a
  faithful image of that regime, never an isomorphism with physical reality.

  Twins: Coq/FreeEnergyLandscape.v, Agda/FreeEnergyLandscape.agda, Haskell/UMST/FreeEnergyLandscape.hs.
  Zero `axiom` / `sorry`.
-/

import OneInequalitySecondLaw

open UMST.LandauerLaw UMST.OneInequalitySecondLaw

namespace UMST.FreeEnergyLandscape

/-- The environment: the heat bath and the reference potential the free energies are measured above. -/
structure Environment where
  bath : HeatBath
  reference : ℕ

/-- A free-energy landscape over an environment: its free energy above the reference, in quanta of k_B·T. -/
structure Landscape (E : Environment) where
  free : ℕ

/-- An admissible morphism a → b: work, information and dissipation with the balance F_a + W + I = F_b + D. -/
@[ext]
structure Hom {E : Environment} (a b : Landscape E) where
  work : ℕ
  info : ℕ
  dissipation : ℕ
  balance : a.free + work + info = b.free + dissipation

variable {E : Environment}

/-- The one-inequality step of a morphism: ΔF, work and information in joules, information in nats. -/
noncomputable def Hom.toStep {a b : Landscape E} (h : Hom a b) : Step where
  bath := E.bath
  deltaF := kB * E.bath.bathTemp.val * ((b.free : ℝ) - a.free)
  wIn := kB * E.bath.bathTemp.val * h.work
  infoI := h.info

/-- Every morphism is an instance of the one inequality ΔF ≤ W_in + k_B·T·I of the SecondLaw predicate. -/
theorem hom_oneInequality {a b : Landscape E} (h : Hom a b) : oneInequality h.toStep := by
  show kB * E.bath.bathTemp.val * ((b.free : ℝ) - a.free) ≤
    kB * E.bath.bathTemp.val * h.work + kB * E.bath.bathTemp.val * h.info
  have hk : 0 < kB * E.bath.bathTemp.val := mul_pos kB_pos E.bath.bathTemp.property
  have hb : ((a.free : ℝ) + h.work + h.info) = (b.free : ℝ) + h.dissipation := by exact_mod_cast h.balance
  have hd : (0 : ℝ) ≤ h.dissipation := Nat.cast_nonneg _
  have he : (b.free : ℝ) - a.free = h.work + h.info - h.dissipation := by linarith
  rw [he]
  nlinarith [mul_nonneg hk.le hd]

/-- A morphism of given work and information exists exactly when the free energy rises by at most W + I. -/
theorem admissible_iff (a b : Landscape E) (w i : ℕ) :
    (∃ h : Hom a b, h.work = w ∧ h.info = i) ↔ b.free ≤ a.free + w + i := by
  constructor
  · rintro ⟨h, rfl, rfl⟩
    have := h.balance
    omega
  · intro hle
    exact ⟨⟨w, i, a.free + w + i - b.free, by omega⟩, rfl, rfl⟩

/-- A morphism that raises the free energy with no work and no information is refused: it has no term. -/
theorem hom_uphill_refused (a : Landscape E) (n : ℕ) (h : Hom a ⟨a.free + 1 + n⟩) (hw : h.work = 0)
    (hi : h.info = 0) : False := by
  have := h.balance
  simp only [hw, hi] at this
  omega

/-- The identity: no work, no information, no dissipation. -/
def idHom (a : Landscape E) : Hom a a := ⟨0, 0, 0, rfl⟩

/-- Composition (the chaining lemma): work, information and dissipation add. -/
def compose {a b c : Landscape E} (f : Hom a b) (g : Hom b c) : Hom a c :=
  ⟨f.work + g.work, f.info + g.info, f.dissipation + g.dissipation, by
    have h1 := f.balance; have h2 := g.balance; omega⟩

/-- Left identity of composition. -/
theorem comp_id_left {a b : Landscape E} (f : Hom a b) : compose (idHom a) f = f := by
  ext <;> simp [compose, idHom]

/-- Right identity of composition. -/
theorem comp_id_right {a b : Landscape E} (f : Hom a b) : compose f (idHom b) = f := by
  ext <;> simp [compose, idHom]

/-- Associativity of composition. -/
theorem comp_assoc {a b c d : Landscape E} (f : Hom a b) (g : Hom b c) (h : Hom c d) :
    compose (compose f g) h = compose f (compose g h) := by
  ext <;> simp [compose, Nat.add_assoc]

/-- The tensor of landscapes: side by side over the shared environment, free energies add. -/
def tensor (a b : Landscape E) : Landscape E := ⟨a.free + b.free⟩

/-- The trivial system, unit of the tensor. -/
def unit : Landscape E := ⟨0⟩

/-- The tensor of morphisms: costs add; admissible morphisms are closed under the tensor. -/
def tensorHom {a b a' b' : Landscape E} (f : Hom a b) (g : Hom a' b') : Hom (tensor a a') (tensor b b') :=
  ⟨f.work + g.work, f.info + g.info, f.dissipation + g.dissipation, by
    have h1 := f.balance; have h2 := g.balance; simp only [tensor]; omega⟩

/-- The trivial system is a left unit of the tensor. -/
theorem tensor_unit_left (a : Landscape E) : tensor unit a = a := by
  simp [tensor, unit]

/-- The trivial system is a right unit of the tensor. -/
theorem tensor_unit_right (a : Landscape E) : tensor a unit = a := by
  simp [tensor, unit]

/-- The tensor is associative. -/
theorem tensor_assoc (a b c : Landscape E) : tensor (tensor a b) c = tensor a (tensor b c) := by
  simp [tensor, Nat.add_assoc]

/-- The tensor is symmetric. -/
theorem tensor_symm (a b : Landscape E) : tensor a b = tensor b a := by
  simp [tensor, Nat.add_comm]

/-- A store: a morphism that releases free energy with no work and no information. -/
def isStore {a b : Landscape E} (h : Hom a b) : Prop := h.work = 0 ∧ h.info = 0 ∧ b.free < a.free

/-- A trigger: a morphism that raises the free energy, paid by work or information. -/
def isTrigger {a b : Landscape E} (_h : Hom a b) : Prop := a.free < b.free

/-- An engine: a cycle (equal free energies) driven by information. -/
def isEngine {a b : Landscape E} (h : Hom a b) : Prop := a.free = b.free ∧ 0 < h.info

/-- A heat pump: a cycle (equal free energies) driven by work. -/
def isHeatPump {a b : Landscape E} (h : Hom a b) : Prop := a.free = b.free ∧ 0 < h.work

/-- A catalyst c: a morphism on c ⊗ x that is the tensor of the identity on c with a morphism on x. -/
def isCatalyst (c : Landscape E) {x y : Landscape E} (h : Hom (tensor c x) (tensor c y)) : Prop :=
  ∃ m : Hom x y, h = tensorHom (idHom c) m

/-- Dual pair (store and trigger, the opposite morphism): the morphism back up a released step pays the released
    free energy and its own dissipation, F_b + W' + I' = F_a + D' for every g : b → a. -/
theorem store_trigger_dual {a b : Landscape E} (g : Hom b a) :
    b.free + g.work + g.info = a.free + g.dissipation :=
  g.balance

/-- Hysteresis: around a closed loop a → b → a the input is dissipated exactly, W + I = D. -/
theorem loop_dissipates_input {a b : Landscape E} (f : Hom a b) (g : Hom b a) :
    (compose f g).work + (compose f g).info = (compose f g).dissipation := by
  have := (compose f g).balance
  omega

/-- A positive semidefinite two-form [[a, c], [c, b]] on naturals: 2·c·x·y ≤ a·x² + b·y² at every (x, y). -/
def PSD (a b c : ℕ) : Prop := ∀ x y : ℕ, x * (y * (c + c)) ≤ a * (x * x) + b * (y * y)

/-- Transducer bound (S11): a positive semidefinite two-form bounds its cross coefficient, c² ≤ a·b, so the
    coupling k² = c²/(a·b) is at most one. -/
theorem transducer_bound (a b c : ℕ) (h : PSD a b c) : c * c ≤ a * b := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    have h1 := h (b + 1) 1
    rcases Nat.eq_zero_or_pos c with hc | hc
    · subst hc; simp
    · exfalso
      simp only [zero_mul, zero_add, one_mul, mul_one] at h1
      have : (b + 1) * 1 ≤ (b + 1) * (c + c) := Nat.mul_le_mul_left _ (by omega)
      omega
  · have h1 := h c a
    have hx : c * (a * (c + c)) = a * (c * c) + a * (c * c) := by ring
    have hy : b * (a * a) = a * (a * b) := by ring
    rw [hx, hy] at h1
    have h2 : a * (c * c) ≤ a * (a * b) := by omega
    exact Nat.le_of_mul_le_mul_left h2 ha

/-- Propagation (S13): a release front that turns a ⊗ c into b ⊗ c' with no external work or information advances
    admissibly exactly when the trigger cost c' − c is met by the released exergy a − b. -/
theorem propagation_iff (a b c c' : Landscape E) :
    (∃ h : Hom (tensor a c) (tensor b c'), h.work = 0 ∧ h.info = 0) ↔ c'.free + b.free ≤ a.free + c.free := by
  rw [admissible_iff]
  simp only [tensor]
  omega

end UMST.FreeEnergyLandscape
