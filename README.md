<!-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar -->
<!-- SPDX-License-Identifier: Apache-2.0 -->

<!--
-->
<!-- markdownlint-disable-file MD013 MD040 MD001 MD026 MD022 MD032 MD051 MD042 — hero README is intentionally dense; other docs stay strict via shared config. -->

<div align="center">

# The thermodynamic cost of acting

`umst-formal` — acting / economic-admissibility formal fiber

> _This ecosystem is dedicated to the thousands of unnamed contributors who wrote formal proofs, maintained open-source compilers, and built mathematical libraries for years — often without evidence that any of it would be used beyond pure theory. They chose to make their work free, because they understood that knowledge about physical reality cannot be owned. Whatever this system achieves is yours._

_Every proposed transition is a claim on coherence. The gate answers in the negative as often as the model demands. What survives is what the inequalities allow._

<!-- readme:status -->
[![Figure 1: CI](https://github.com/tytolabs/umst-formal/actions/workflows/ci.yml/badge.svg)](https://github.com/tytolabs/umst-formal/actions/workflows/ci.yml)
[![Figure 2: CI Lean](https://github.com/tytolabs/umst-formal/actions/workflows/lean.yml/badge.svg)](https://github.com/tytolabs/umst-formal/actions/workflows/lean.yml)
[![Figure 3: CI Haskell](https://github.com/tytolabs/umst-formal/actions/workflows/haskell.yml/badge.svg)](https://github.com/tytolabs/umst-formal/actions/workflows/haskell.yml)
[![Figure 4: CI Formal Agda Coq](https://github.com/tytolabs/umst-formal/actions/workflows/formal.yml/badge.svg)](https://github.com/tytolabs/umst-formal/actions/workflows/formal.yml)
[![Figure 5: License MIT](https://img.shields.io/badge/License-MIT-black.svg)](LICENSE)
<!-- /readme:status -->

</div>

## Economic acting fiber
Knowing (observation cost) is mechanised in the sibling double-slit fiber. **Acting** is this tree: once you propose a state change, the formal layer asks whether that change is **admissible** under mass and dissipation constraints, and how Shannon/Landauer-style costs compose along Kleisli sequences of gate-checked steps. Optimism is not an axiom.

**Role.** Machine-checked formalizations (Lean 4 · Agda · Coq · Haskell QuickCheck) of the **thermodynamic admissibility gate** for **acts and commitments** — rational state changes, Shannon/Landauer bookkeeping, and Kleisli composition of gate-checked steps. This is a **proof tree**, not a runtime solver and not an MCP host.

**The gate idea.** A proposed transition is admissible only if mass/density and free-energy (Clausius–Duhem) constraints hold under explicit hypotheses — structural accept/reject in logic, not a soft penalty at inference time.

**Repository:** ``tytolabs/umst-formal`` — **acting** fiber: machine-checked economic admissibility and Kleisli composition (Lean · Agda · Coq · Haskell).

## Shared stack

Matter, knowing, acting and time.

These public repos share **one** thermodynamic admissibility gate, applied across domains:

| Domain | Public repo | Role |
|:---|:---|:---|
| **Matter** | ``umst-manifold`` + ``umst-concrete-cartridge`` | DEC carrier + cementitious constitutive law |
| **Knowing** | ``umst-formal-double-slit`` | Observation / measurement-cost formal fiber |
| **Acting** | **this repo** (``umst-formal``) **← you are here** | Economic-admissibility formal fiber |
| **Time** | ``umst-ucrs`` | Temporal witness / stamp spine |

Sibling links only — no paper-series arc naming in this README. Already-public per-repo DOI badges stay where they exist.

**Acting fiber** (economic admissibility proofs). Runtime DEC gate, arena hot path, and MCP live in ``umst-manifold`` and ``umst-concrete-cartridge``.

## Real objects

Categorical objects, not the proofs themselves.

| Symbol | Role | Defined at |
|:---|:---|:---|
| `ThermodynamicSystem K S` | Objects: states with density + free energy over scalar field `K` | [`Lean/Core/State.lean:9`](Lean/Core/State.lean) |
| `CoreAdmissible K S` | 1-step morphism: mass metric ball + free-energy descent | [`Lean/Core/Gate.lean:23`](Lean/Core/Gate.lean) |
| `CoreAdmissibleN` | N-step mass-budget path | [`Lean/Core/Gate.lean:29`](Lean/Core/Gate.lean) |
| `KleisliArrow` / `WellTyped` / `kleisliCompose` | Kleisli morphisms that only fire when the step is admissible | [`Lean/Core/Constitutional.lean:9–32`](Lean/Core/Constitutional.lean) |
| `econ_kleisliComposeWellTypedN` | Economic-layer re-export of graded Kleisli composition | [`Lean/Economic/KleisliAdmissibilityComposition.lean:14`](Lean/Economic/KleisliAdmissibilityComposition.lean) |
| Compat `Admissible` | Legacy cement cartridge alias over `ConcreteAdmissible` | [`Lean/Compat/Gate.lean:15`](Lean/Compat/Gate.lean) |

Port detail across Core / Concrete / Compat: [`FORMAL_FOUNDATIONS.md`](FORMAL_FOUNDATIONS.md).

<details>
<summary><strong>Table of contents</strong> (detailed map + outline)</summary>
<br>

Top-level map

| Block | Jump |
|:---|:---|
| Foundations | [§1](#1-economic-acting-fiber) · [§2](#2-proof-architecture--layers) · [§3](#3-cross-domain-integration-specifications) |
| Layout & ops | [§4](#4-layout) · [§5](#5-surfaces--build) · [§6](#6-usage) |
| Verification & docs | [§7](#7-cross-language-verification) · [§8](#8-documentation-hub) |
| Agents & wrap-up | [§9](#9-agent-protocol) · [§10 Honesty](#10-honesty-and-limits) · [§11 Conclusion](#11-conclusion) · [Related](#related-repositories) · [Authors](#authors) · [Acknowledgments](#acknowledgments) · [Contributions](#contributions) · [References](#references) · [License](#license) |

**Section index** — every entry links to a stable anchor (`README.md#…`); collapsible sections use `<details>` but share the same deep-link fragments.

- [§1 Economic acting fiber](#1-economic-acting-fiber)
- [Seventeen Economic modules](#seventeen-economic-modules)
- [Meso-scale features](#meso-scale-features)
- [Safety limits](#safety-limits)
- [Shared stack vs this fiber](#shared-stack-vs-this-fiber)
- [§2 Proof architecture & layers](#2-proof-architecture--layers)
- [§3 Cross-domain integration specifications](#3-cross-domain-integration-specifications)
  - [3.1 Catalog / agent cold-consume](#31-catalog--agent-cold-consume)
  - [3.2 Propose→gate / Economic predicates](#32-proposegate--economic-predicates)
  - [3.3 Kleisli multi-step commitments](#33-kleisli-multi-step-commitments)
  - [3.4 Cross-fiber links](#34-cross-fiber-links)
- [§4 Layout](#4-layout)
  - [Layer relationships](#layer-relationships)
  - [Categorical backbone](#categorical-backbone-sketch)
- [§5 Surfaces & build](#5-surfaces--build) ([Prerequisites](#prerequisites))
- [§6 Usage](#6-usage)
- [§7 Cross-language verification](#7-cross-language-verification)
- [§8 Documentation hub](#8-documentation-hub)
- [§9 Agent protocol](#9-agent-protocol)
  - [9.1 Shared stack](#91-shared-stack)
  - [9.2 Hot vs cold](#92-hot-vs-cold)
  - [9.3 Rules and remediation](#93-rules-and-remediation)
  - [9.4 Use of theorem names and predicates](#94-use-of-theorem-names-and-predicates)
  - [9.5 Backlog](#95-backlog)
  - [9.6 Gate-checked acting and fiber boundaries](#96-gate-checked-acting-and-fiber-boundaries)
- [§10 Honesty and limits](#10-honesty-and-limits)
- [§11 Conclusion](#11-conclusion)
  - [Results](#results)
  - [Findings](#findings)
  - [Continuum backlog](#continuum-backlog)
- [Related repositories](#related-repositories)
- [Authors](#authors)
- [Acknowledgments](#acknowledgments)
- [Contributions](#contributions)
  - [New material class](#new-material-class)
  - [Correspondence to the Rust kernel](#correspondence-to-the-rust-kernel)
- [References](#references)
- [License](#license)

</details>

---

## 1. Economic formal layer

Growth can outrun friction in the stories people tell. The formal layer does not endorse those stories. It **binds** them: **`Lean/Economic/`** writes burden and information as **classical** quantities and keeps surrogate alarms explicit — thresholds and margins, not black-box “detectors” ([`SAFETY-LIMITS.md`](SAFETY-LIMITS.md), [`Docs/FALSIFIABILITY_DASHBOARD.md`](Docs/FALSIFIABILITY_DASHBOARD.md)).

## Seventeen Economic modules

Shared scaffolding lives in [`Lean/Economic/EconomicDomain.lean`](Lean/Economic/EconomicDomain.lean). Each file below is a **lake** root; proofs **compose** existing gate, Landauer, and information theory lemmas (**no** project axioms; physics enters only as the hypothesis `SecondLaw`).

| # | Module | Plain-English purpose |
|---|--------|------------------------|
| 1 | [`EconomicTemperature.lean`](Lean/Economic/EconomicTemperature.lean) | Relates a Shannon-style information rate to a Landauer-scale “economic temperature” bracket. |
| 2 | [`BurdenRecursionIsAdmissible.lean`](Lean/Economic/BurdenRecursionIsAdmissible.lean) | Shows a discrete burden update stays compatible with the thermodynamic gate when hypotheses hold. |
| 3 | [`StochasticBurdenExpectation.lean`](Lean/Economic/StochasticBurdenExpectation.lean) | Studies mean burden under symmetric noise and geometric decay of the deterministic part. |
| 4 | [`DynamicEpsilonCalibration.lean`](Lean/Economic/DynamicEpsilonCalibration.lean) | Maps observables into an entropy-margin parameter using the Landauer bridge under stated assumptions. |
| 5 | [`SelfReferentialEconomicTensor.lean`](Lean/Economic/SelfReferentialEconomicTensor.lean) | Packages contractive / iterated burden-style updates without paradoxical fixed-point logic. |
| 6 | [`NPVIsSpecialCaseOfThermodynamicBurden.lean`](Lean/Economic/NPVIsSpecialCaseOfThermodynamicBurden.lean) | Recovers ordinary discounted-sum behaviour when entropy cost is turned off. |
| 7 | [`HallucinationDetector.lean`](Lean/Economic/HallucinationDetector.lean) | Classical surrogate flag when adoption entropy crosses a user-set threshold (not semantic truth). |
| 8 | [`LowEntropyLieDetector.lean`](Lean/Economic/LowEntropyLieDetector.lean) | Classical surrogate relating dissipation margin to entropy slack — not deception detection in the wild. |
| 9 | [`CreativityBudget.lean`](Lean/Economic/CreativityBudget.lean) | Separates declared output cost from an explicit creative slack so benign exploration is not conflated with gate violation. |
| 10 | [`ThermodynamicUncertaintyCertificate.lean`](Lean/Economic/ThermodynamicUncertaintyCertificate.lean) | Bundles proved quantities into a certificate-style tuple for documentation, not a legal seal. |
| 11 | [`PhysicsConstrainedAI.lean`](Lean/Economic/PhysicsConstrainedAI.lean) | Stages “propose then gate-check” so imagination is not equated with admissible action. |
| 12 | [`EpistemicSensingModule.lean`](Lean/Economic/EpistemicSensingModule.lean) | Uses marginal / mutual-information bounds from `InfoTheory` under explicit distributions. |
| 13 | [`KleisliAdmissibilityComposition.lean`](Lean/Economic/KleisliAdmissibilityComposition.lean) | Re-exports or composes constitutional Kleisli lemmas for multi-step admissibility. |
| 14 | [`NuanceIsolator.lean`](Lean/Economic/NuanceIsolator.lean) | Splits classical “productive” vs “waste” cost lines for bookkeeping, not aesthetic judgment. |
| 15 | [`HorizonAwareGrounding.lean`](Lean/Economic/HorizonAwareGrounding.lean) | Compares short- vs long-horizon weights under hypotheses (no free lookahead oracle). |
| 16 | [`CollectiveCoherenceCost.lean`](Lean/Economic/CollectiveCoherenceCost.lean) | Adds a classical penalty term for multi-agent spread / disagreement, user-parameterised. |
| 17 | [`CreativeExplorationTolerance.lean`](Lean/Economic/CreativeExplorationTolerance.lean) | Allows a temporary high-dissipation window for exploration when hypotheses explicitly permit it. |

**Index of claims:** full cross-layer map in [`PROOF-STATUS.md`](PROOF-STATUS.md).

## Meso-scale features

High-level view of the meso-scale features.

- **Physics-constrained AI with an imagination sandbox** — propose freely in the model, then **gate-check** before treating output as admissible ([`PhysicsConstrainedAI.lean`](Lean/Economic/PhysicsConstrainedAI.lean)).
- **Classical surrogate flags** — “hallucination” and “low-entropy lie” names mean **explicit predicates** in [`SAFETY-LIMITS.md`](SAFETY-LIMITS.md), not deployed AI safety products.
- **Nuance and creativity** — productive vs waste split ([`NuanceIsolator.lean`](Lean/Economic/NuanceIsolator.lean)); creative slack ([`CreativityBudget.lean`](Lean/Economic/CreativityBudget.lean)); exploration windows ([`CreativeExplorationTolerance.lean`](Lean/Economic/CreativeExplorationTolerance.lean)).
- **Horizon and collectives** — time-weighted tradeoffs ([`HorizonAwareGrounding.lean`](Lean/Economic/HorizonAwareGrounding.lean)); collective penalty ([`CollectiveCoherenceCost.lean`](Lean/Economic/CollectiveCoherenceCost.lean)).
- **Automatic visuals (GIF/PNG)** — `make visuals` or `python3 scripts/generate_visuals.py` ([`requirements-visuals.txt`](requirements-visuals.txt)); CI job **`visuals`**. Checked-in fixtures can illustrate **exponential decay** of burden-style series (pedagogical plots — not a claim about real markets or ML loss curves without separate data).

## Safety limits

Read this section before citing the work externally.

- This framework **measures dissipation-style costs** and **biases reasoning toward lower-dissipation paths** under the model — it does **not** define **moral truth**, **legal compliance**, or **factual correctness** of natural-language claims.
- Truth and values **remain human**, cultural, and goal-dependent. The Lean code says what follows **from explicit axioms and hypotheses**, not what society ought to do.
- Economic and “AI safety” **names are not certifications**. For observation-cost formalizations, see sibling ``umst-formal-double-slit`` (public DOI kept on that artifact). Deployment / surrogate claims: [`Docs/FALSIFIABILITY_DASHBOARD.md`](Docs/FALSIFIABILITY_DASHBOARD.md).
- Soften **none** of the above. Prefer under-claiming.

## Shared stack vs this fiber

This repo is the **Acting** row of the gate-spine table above. It does **not** depend on the double-slit package unless you add a dependency. Both fibers share the single project Lean **`axiom`** pattern documented in [`FORMAL_FOUNDATIONS.md`](FORMAL_FOUNDATIONS.md) (`physicalSecondLaw`). Sibling lake-root counts for Knowing live in that sibling’s README / `PROOF-STATUS.md` (do not hardcode here).

---

## 2. Proof architecture & layers

The **Acting** fiber proves **admissibility of proposed transitions** under mass and dissipation constraints, then composes gate-checked steps via Kleisli structure. Economic modules are **classical meso-layer predicates** — parameterised, not oracles ([`SAFETY-LIMITS.md`](SAFETY-LIMITS.md)).

```mermaid
flowchart LR
    subgraph cold [Cold proof build — this repo]
        LEAN[Lean 76 roots]
        AGDA[Agda spec]
        COQ[Coq + extract]
        HS[Haskell QuickCheck]
    end
    subgraph siblings [Runtime siblings — not here]
        MAN[manifold DEC + catalog lock]
        MCP[concrete MCP umst_*]
        UCRS[ucrs stamps]
    end
    LEAN -->|export digest| MAN
    MAN -->|witness R0| MCP
    MCP -->|accept + stamp| UCRS
```

Agents **consume** exported witnesses and cite theorem names — they do **not** run `lake build` on the inference path. See [Hot arena vs cold edge](#hot-arena-vs-cold-edge).

<details>
<summary><strong>Four core invariants (all formal layers)</strong></summary>

| # | Invariant | Physical meaning | Formal statement |
|---|-----------|------------------|------------------|
| 1 | Mass conservation | Density cannot jump discontinuously | Single-step mass gap bounded by `delta` (see `Gate.lean`) |
| 2 | Clausius–Duhem | Free energy must not increase (2nd law model) | `D_int = -rho * psi_dot >= 0` |
| 3 | Hydration irreversibility | Hydration cannot reverse | `alpha_new >= alpha_old` |
| 4 | Strength monotonicity | Undamaged concrete does not lose strength | `fc_new >= fc_old` |

</details>

## 3. Cross-domain integration specifications

**Role of this section.** Acting is the fiber that answers: _may this state change commit?_ Optimism is not an axiom. Once you propose a transition, mass and Clausius–Duhem constraints decide admissibility — and Kleisli composition decides whether a _sequence_ of steps may commit. Open a persona below for surface, pipeline, outcome, and an honest limit.

This is a **proof tree**, not a runtime solver and not an MCP host. Matter runs DEC on manifold/concrete; Knowing owns observation cost in ``umst-formal-double-slit``; Time stamps commitments in ``umst-ucrs``. Acting supplies the machine-checked **commitment / economic-predicate** vocabulary those siblings compose through — not moral or legal truth.

<a id="31-catalog--agent-cold-consume"></a>
<details>
<summary><b>1. Catalog / agent cold-consume</b> (Agent integrators, manifold witnesses)</summary>

- **Domain Focus / Integration Surface:** Exported witnesses and theorem names — agents **consume** them; they do not `lake build` mid-inference ([§9.2](#92-hot-vs-cold)).

- **Composition / Pipeline:** Pin the digest from manifold ``artifacts/catalog.lock.json`` → cite names from [`PROOF-STATUS.md`](PROOF-STATUS.md). Runtime MCP tools live only in concrete ``AGENT_MCP.md``.

- **Computational Outcome:** A cold, digest-pinned vocabulary of admissible acts that agents and CI can cite without rebuilding Lean on a robot.

- **Honest limit:** Never hardcode rival catalog SHAs. Counts @ `python3 scripts/lean_declaration_stats.py` SHA only — script wins when prose drifts.

</details>

<a id="32-proposegate--economic-predicates"></a>
<details>
<summary><b>2. Propose→gate / Economic predicates</b> (Control AI, safety documentation)</summary>

- **Domain Focus / Integration Surface:** [`PhysicsConstrainedAI.lean`](Lean/Economic/PhysicsConstrainedAI.lean) — propose freely, then gate-check before treating output as admissible. Surrogate “detector” names are scoped in [`SAFETY-LIMITS.md`](SAFETY-LIMITS.md).

- **Composition / Pipeline:** `PhysicsConstrainedAI` stages imagination vs admissibility. Modules such as `HallucinationDetector` and `LowEntropyLieDetector` are **threshold predicates** under explicit hypotheses — classical bookkeeping, not black-box products.

- **Computational Outcome:** A shared language for burden, creativity slack, collective spread, and horizon-aware grounding that documents _margins_, not legal seals.

- **Honest limit:** Economic module names are **not** certifications or semantic truth detectors. Read [`SAFETY-LIMITS.md`](SAFETY-LIMITS.md) before citing off-repo.

</details>

<a id="33-kleisli-multi-step-commitments"></a>
<details>
<summary><b>3. Kleisli multi-step commitments</b> (Multi-step agents, constitutional control)</summary>

- **Domain Focus / Integration Surface:** `CoreAdmissible` + `kleisliCompose` — [`Core/Gate.lean:23`](Lean/Core/Gate.lean), [`Core/Constitutional.lean:32`](Lean/Core/Constitutional.lean).

- **Composition / Pipeline:** `State₀ --[f admissible]--> State₁ --[g admissible]--> State₂`. N-step folds use `kleisliFoldWellTypedN` ([`KleisliAdmissibilityComposition.lean`](Lean/Economic/KleisliAdmissibilityComposition.lean)).

- **Computational Outcome:** Multi-step agent plans are well-typed only when **every** step is `CoreAdmissible` — a rejected middle step cannot be papered over by a later “success”.

- **Honest limit:** Physics runtime = manifold/concrete. This tree proves the admissibility _vocabulary_, not DEC solvers or MCP stdio.

</details>

<a id="34-cross-fiber-links"></a>
<details>
<summary><b>4. Cross-fiber links</b> (Knowing, Time, Matter siblings)</summary>

- **Domain Focus / Integration Surface:** Acting owns predicates. Knowing owns observation cost (``umst-formal-double-slit``). Time owns stamps (``umst-ucrs``). Matter owns DEC + constitutive runtime (``umst-manifold`` / concrete).

- **Composition / Pipeline:** `ConcreteAdmissible` compat mirrors the cartridge gate. UCRS stamps when commitments land. Acting does not run sync protocol and does not re-prove Englert.

- **Computational Outcome:** Sibling links instead of duplicated Englert tables or `ucrs_seq` mechanics — compositional integrity across the gate spine.

- **Honest limit:** Does not prove Englert / Kraus or validate constitutive law — cite the correct fiber.

</details>

**Cross-domain impact.** Any autonomous system that **acts** — commits state, spends credit, publishes a decision — can be modeled as a Kleisli sequence of gate-checked steps. This repo is the machine-checked vocabulary for that **acting** slice of the shared gate: propose freely, admit only what mass and dissipation allow, and refuse to treat Economic predicate names as deployed safety products.

<details>
<summary><strong>Kleisli composition sketch (Acting fiber)</strong></summary>

```text
State₀ --[f admissible]--> State₁ --[g admissible]--> State₂
         kleisliCompose f g  :  WellTyped only when BOTH steps CoreAdmissible
```

- **Objects:** `ThermodynamicSystem K S` with density field and free energy ([`Core/State.lean:9`](Lean/Core/State.lean)).
- **1-step morphisms:** `CoreAdmissible` — mass ball + Clausius–Duhem descent ([`Core/Gate.lean:23`](Lean/Core/Gate.lean)).
- **N-step:** `CoreAdmissibleN` composes mass budgets across sequences ([`Core/Gate.lean:29`](Lean/Core/Gate.lean)).
- **Kleisli:** `kleisliCompose` in [`Core/Constitutional.lean:32`](Lean/Core/Constitutional.lean); Economic re-export [`KleisliAdmissibilityComposition.lean:14`](Lean/Economic/KleisliAdmissibilityComposition.lean).

Headline identifiers agents may cite as witnesses: `admissibleN_compose`, `gateCheckSound`, `kleisliFoldWellTypedN`, `powers_monotone` (full index: [`PROOF-STATUS.md`](PROOF-STATUS.md)).

</details>

<details>
<summary><strong>Economic module groups (17 roots) — agent takeaway</strong></summary>

| Group | Modules | Agent takeaway |
|:---|:---|:---|
| **Burden / NPV** | `BurdenRecursionIsAdmissible`, `StochasticBurdenExpectation`, `NPVIsSpecialCaseOfThermodynamicBurden`, `SelfReferentialEconomicTensor` | Discrete burden updates stay gate-compatible under hypotheses |
| **Calibration** | `DynamicEpsilonCalibration`, `ThermodynamicUncertaintyCertificate` | Certificate tuples document margins — not legal seals |
| **Surrogate flags** | `HallucinationDetector`, `LowEntropyLieDetector` | Threshold predicates only — [`SAFETY-LIMITS.md`](SAFETY-LIMITS.md) |
| **Creativity / horizon** | `CreativityBudget`, `CreativeExplorationTolerance`, `HorizonAwareGrounding`, `NuanceIsolator` | Exploration windows are explicit hypotheses |
| **Collective / sensing** | `CollectiveCoherenceCost`, `EpistemicSensingModule` | Spread penalties and MI bounds are parameterised |
| **Control staging** | `PhysicsConstrainedAI`, `KleisliAdmissibilityComposition` | Propose freely; gate-check before treating output as admissible |

</details>

---

## 4. Layout

<details>
<summary><strong>Architecture tree</strong></summary>

```text
umst-formal/
├── Agda/                   Default `make check` (see Agda/Makefile)
│   ├── Gate.agda … Helmholtz.agda  (core + CSG / Eikonal)
│   ├── Naturality.agda, Activation.agda, DIB-Kleisli.agda
│   ├── InfoTheory.agda, MeasurementCost.agda
│   └── LandauerEinsteinTrace.agda  (mass equivalent scales linearly with temperature)
├── Coq/                    `make` → `.vo` + OCaml extraction
│   ├── Gate.v, Constitutional.v, LandauerEinsteinBridge.v
│   ├── InfoTheory.v, MeasurementCost.v
│   └── Extraction.v
├── Lean/                   Mathlib 4.14 — **62** `lakefile` roots (authoritative list: `lakefile.lean`)
│   ├── Gate … JenningsGelSpace.lean  (33 non-`Economic.*` roots incl. FPD, `Memory.*`, cartridge anchors)
│   ├── Economic/*.lean               (18 `Economic.*` theorem roots + `EconomicDomain` definitions)
│   ├── lakefile.lean, lean-toolchain
│   └── _check_ext.lean               (scratch — not a root)
├── Haskell/                See Haskell/README.md — 33 QuickCheck props + optional FFI
├── ffi-bridge/             C ABI to umst-core (no README; see PROOF-REPLAY.md)
├── scripts/                lean_declaration_stats.py, check_print_axioms.sh, generate_visuals.py, …
├── visuals/, Makefile      `make lean-build`, `make lean-stats`, `make lean-print-axioms`, `make visuals`
├── Docs/                   PROOF-REPLAY, COUNT-METHODOLOGY, FALSIFIABILITY_DASHBOARD, roadmaps, …
├── PROOF-STATUS.md         Master cross-layer index
├── FORMAL_FOUNDATIONS.md   Axioms, audit, paper-claim map
└── SAFETY-LIMITS.md        Economic surrogate scope
```

### Layer relationships

From specification through bridge to Rust.

```
┌─────────────────────────────────────────────────────────────────┐
│  Agda — specification                                           │
└──────────────┬──────────────────────────────────────────────────┘
               ▼
┌─────────────────────────────────────────────────────────────────┐
│  Coq — QArith proofs + OCaml extraction                         │
└──────────────┬──────────────────────────────────────────────────┘
               ▼
┌─────────────────────────────────────────────────────────────────┐
│  Haskell — QuickCheck + optional FFI to Rust                    │
└──────────────┬──────────────────────────────────────────────────┘
               ▼
┌─────────────────────────────────────────────────────────────────┐
│  Optional FFI correspondence (Rust gate executable — not this proof tree) │
└─────────────────────────────────────────────────────────────────────────────┘
```

Lean sits beside Agda/Coq as a first-class machine-checked layer (not shown as a sequential “after Haskell” step). This diagram is pedagogical — it does **not** mean Lean proofs run on the inference path.

### Categorical backbone

Objects include `MaterialClass`, `ThermodynamicState`, `Bool`; the gate is a natural transformation on materialised state pairs; mass conservation is monoidal; DIB lives in a Kleisli category over state. See [Docs/OnePager-Categorical.tex](Docs/OnePager-Categorical.tex).

</details>

---

## 5. Surfaces & build

| Surface | Command | Role |
|:---|:---|:---|
| **Lean 4** | `cd Lean && lake build` | Primary Mathlib proof layer |
| **Agda** | `cd Agda && make check` | Specification layer |
| **Coq** | `cd Coq && make` | QArith proofs + extraction |
| **Haskell** | `cabal test umst-properties` | QuickCheck properties |
| **Visuals** | `make visuals` | Pedagogical fixtures (optional) |
| **FFI bridge** | `cd ffi-bridge && cargo build --release` | Optional Rust correspondence |

<a id="prerequisites"></a>

**Prerequisites:**

| Tool | Version | Purpose |
|------|---------|---------|
| Rust | 1.75+ | FFI bridge |
| Agda | 2.6.4+ | Proofs |
| Coq | 8.18+ | Proofs + extraction |
| Lean | 4.14.0 | Mathlib proofs |
| GHC / cabal | 9.6+ / 3.10+ | Haskell |

Full environment notes: **[Docs/PROOF-REPLAY.md](Docs/PROOF-REPLAY.md)**.

---

## 6. Usage

```bash
git checkout e41278c   # or origin/main
python3 scripts/lean_declaration_stats.py
# after lake build:
bash scripts/check_print_axioms.sh
cd Lean && lake build
```

See Lean count paste @ `522d944` in [Status pointer](#status-pointer). Full build matrix:

```bash
./scripts/check-formal-environment.sh   # optional

cd ffi-bridge && cargo build --release && cd ..
cd Agda && make check && cd ..
cd Coq && make && cd ..
cd Lean && lake build && cd ..
cd Haskell && cabal build lib:umst-formal -f -with-ffi && cabal test umst-properties -f -with-ffi && cd ..

make lean-stats
make lean-print-axioms
make visuals   # optional pedagogical plots
```

**Haskell paste:** representative at `e41278c`.

```text
cd Haskell && cabal test umst-properties -f -with-ffi
=== 33 properties passed ===
```

**Agda / Coq:** optional `formal.yml` mirror.

```bash
cd Agda && make check && cd ..
cd Coq && make && cd ..
```

---

## Constants

Every constant is cited, measured or derived. The seven defining constants of the SI are exact by definition and
carry their authority; a measured constant carries its standard uncertainty; a derived constant is a theorem in Lean,
Coq and Agda and a checked property in Haskell. All values are exact rationals, so every language checks them by exact
arithmetic. The table below lists the constants of the acting fibre and the shared defining constants;
`umst-formal-double-slit` lists the knowing fibre's.

The single source is `constants/constants.json`. `python3 scripts/gen_constants.py` writes `Lean/Constants/SI.lean`,
`Coq/Constants/SI.v`, `Agda/Constants/SI.agda`, `Haskell/UMST/Constants/SI.hs` and this table, and CI fails when any of
them differs from the table. `Lean/Constants/SIBridge.lean` proves that the real-valued constants of the Landauer chain
(`kBoltzmannSI`, `LandauerLaw.kB`, `speedOfLightSI`) are these exact values, and states the molar Landauer law and the
Landauer mass equivalent over them. To add a constant, add its row to the table, regenerate, and build.

<!-- constants:begin -->
| Symbol | Constant | Kind | Value | Unit | Derivation or authority | Proved by |
|---|---|---|---|---|---|---|
| ΔνCs | caesium-133 hyperfine transition frequency | cited | 9.19263177 × 10⁹ (exact) | Hz | SI2019 | a definition (cited) |
| c | speed of light in vacuum | cited | 2.99792458 × 10⁸ (exact) | m s⁻¹ | SI2019 | a definition (cited) |
| h | Planck constant | cited | 6.62607015 × 10⁻³⁴ (exact) | J s | SI2019 | a definition (cited) |
| e | elementary charge | cited | 1.602176634 × 10⁻¹⁹ (exact) | C | SI2019 | a definition (cited) |
| k_B | Boltzmann constant | cited | 1.380649 × 10⁻²³ (exact) | J K⁻¹ | SI2019 | a definition (cited) |
| N_A | Avogadro constant | cited | 6.02214076 × 10²³ (exact) | mol⁻¹ | SI2019 | a definition (cited) |
| K_cd | luminous efficacy of 540 THz radiation | cited | 6.83 × 10² (exact) | lm W⁻¹ | SI2019 | a definition (cited) |
| R | molar gas constant | derived | 8.31446261815324 (exact) | J mol⁻¹ K⁻¹ | `avogadro * boltzmann` | `gasConstant_value` |
| F | Faraday constant | derived | 9.64853321233100184 × 10⁴ (exact) | C mol⁻¹ | `avogadro * elementaryCharge` | `faraday_value` |
| c² | mass–energy conversion factor | derived | 8.9875517873681764 × 10¹⁶ (exact) | m² s⁻² | `speedOfLight * speedOfLight` | `speedOfLightSquared_value` |
| g_n | standard acceleration of free fall | definition | 9.80665 (exact) | m s⁻² | CGPM1901 | a definition (convention) |
| a | WGS 84 semi-major axis | definition | 6.378137 × 10⁶ (exact) | m | NGA2014 | a definition (convention) |
| 1/f | WGS 84 inverse flattening | definition | 2.98257223563 × 10² (exact) | 1 | NGA2014 | a definition (convention) |
| GM | WGS 84 geocentric gravitational constant | definition | 3.986004418 × 10¹⁴ (exact) | m³ s⁻² | NGA2014 | a definition (convention) |
| ω | WGS 84 nominal mean angular velocity of the Earth | definition | 7.292115 × 10⁻⁵ (exact) | rad s⁻¹ | NGA2014 | a definition (convention) |
| w_n | non-evaporable water at complete hydration (Powers' model) | cited | 2.3 × 10⁻¹, uncertainty not stated | kg per kg cement | Bentz2009 | a definition (cited) |
| w_cs | chemical shrinkage at complete hydration (Powers' model) | cited | 6.4 × 10⁻², uncertainty not stated | kg water per kg cement | Bentz2009 | a definition (cited) |
| w_g | gel water at complete hydration (Powers' model) | cited | 1.9 × 10⁻¹, uncertainty not stated | kg per kg cement | Bentz2009 | a definition (cited) |
| ρ_w | density of water assigned in Powers' model | cited | 1 × 10³, uncertainty not stated | kg m⁻³ | Bentz2009 | a definition (cited) |
| ρ_c | density of cement assigned in Powers' model | cited | 3.15 × 10³, uncertainty not stated | kg m⁻³ | Bentz2009 | a definition (cited) |
| ρ_steel | mass density of structural steel | cited | 7.85 × 10³, uncertainty not stated | kg m⁻³ | EN1993-1-2 | a definition (cited) |
| ρ_Al | mass density of aluminium alloys in structural use | cited | 2.7 × 10³, uncertainty not stated | kg m⁻³ | EN1999-1-1 | a definition (cited) |
| (w/c)* | water-cement ratio at which sealed paste just hydrates completely | derived | 4.2 × 10⁻¹ (exact) | 1 | `nonEvaporableWater + gelWater` | `criticalWcSealed_value` |
| (w/c)_s | water-cement ratio below which space limits complete hydration | derived | 3.56 × 10⁻¹ (exact) | 1 | `nonEvaporableWater + gelWater - chemicalShrinkage` | `criticalWcSpace_value` |
| ρ_c/ρ_w | specific gravity of cement in Powers' model | derived | 3.15 (exact) | 1 | `cementDensity / waterDensity` | `densityRatio_value`, `densityRatio_derivation` |
| v_cs | chemical-shrinkage volume per volume of cement reacted | derived | 2.016 × 10⁻¹ (exact) | 1 | `chemicalShrinkage * densityRatio` | `shrinkageVolume_value` |
| v_gw | gel-water volume per volume of cement reacted | derived | 5.985 × 10⁻¹ (exact) | 1 | `gelWater * densityRatio` | `gelWaterVolume_value` |
| v_cw | capillary water consumed per volume of cement reacted | derived | 1.323 (exact) | 1 | `criticalWcSealed * densityRatio` | `capillaryConsumption_value` |
| w_n − w_cs | water bound into gel solids per mass of cement reacted | derived | 1.66 × 10⁻¹ (exact) | kg per kg cement | `nonEvaporableWater - chemicalShrinkage` | `boundWater_value` |
| v_b | volume of water bound into gel solids per volume of cement reacted | derived | 5.229 × 10⁻¹ (exact) | 1 | `boundWater * densityRatio` | `boundWaterVolume_value` |
| v_gs | gel-solids volume per volume of cement reacted | derived | 1.5229 (exact) | 1 | `1 + boundWaterVolume` | `gelSolidsVolume_value` |
| A | intrinsic strength of the gel in Powers' gel-space law | cited | 2.34 × 10², uncertainty not stated | MPa | Powers1958 | a definition (cited) |
| n | exponent of Powers' gel-space law | cited | 3, uncertainty not stated | 1 | Powers1958 | a definition (cited) |
| Q_C3S | heat released by complete hydration of tricalcium silicate (alite) | measured | 5.17 × 10² ± 1.3 × 10¹ | J/g | Taylor1997 | a definition with its uncertainty (cited) |
| Q_C2S | heat released by complete hydration of dicalcium silicate (belite) | cited | 2.62 × 10², uncertainty not stated | J/g | Taylor1997 | a definition (cited) |
| Q_C3A,AFm | heat released by complete hydration of tricalcium aluminate to AFm | cited | 1.144 × 10³, uncertainty not stated | J/g | Taylor1997 | a definition (cited) |
| Q_C3A,AFt | heat released by complete hydration of tricalcium aluminate to AFt | cited | 1.672 × 10³, uncertainty not stated | J/g | Taylor1997 | a definition (cited) |
| Q_C4AF | heat released by complete hydration of tetracalcium aluminoferrite | cited | 4.18 × 10², uncertainty not stated | J/g | Taylor1997 | a definition (cited) |
| Q_hyd | heat of complete hydration of a portland cement (model default) | policy | 4.5 × 10² (exact) | J/g | model choice: a cement's heat of complete hydration is the mass-weighted sum of its phases' heats, so for a clinker of the four phases it lies between the least and the greatest phase heat; 450 is the gate's default for an unspecified portland cement; range [hydrationHeatC2S, hydrationHeatC3AtoAFt] | `hydrationHeatDefault_in_range` |
| ln2_lo | lower end of the rational enclosure of ln 2 | cited | 6.931471803 × 10⁻¹, uncertainty not stated | 1 | MathlibLogTwoBounds | a definition (cited) |
| ln2_hi | upper end of the rational enclosure of ln 2 | cited | 6.931471808 × 10⁻¹, uncertainty not stated | 1 | MathlibLogTwoBounds | a definition (cited) |
| sigma_0_steel | structural steel Hall-Petch lattice friction stress | cited | 7 × 10⁷ ± 1 × 10⁷ | Pa | Hall1951 | a definition (cited) |
| k_y_steel | structural steel Hall-Petch grain-size strengthening coefficient | cited | 6 × 10⁵ ± 5 × 10⁴ | Pa*m^(1/2) | Petch1953 | a definition (cited) |
| theta_0_over_mu_km | Kocks-Mecking Stage II athermal dislocation storage slope (Table 1) | cited | 5 × 10⁻³ ± 5 × 10⁻⁴ | 1 | KocksMecking2003 | a definition (cited) |
| k_2_km | Kocks-Mecking dynamic recovery coefficient (Table 1) | cited | 1 × 10¹ ± 2 | 1 | KocksMecking2003 | a definition (cited) |
| C_af_steel | Armstrong-Frederick kinematic hardening modulus of structural steel | cited | 2 × 10⁹ ± 2 × 10⁸ | Pa | ArmstrongFrederick1966 | a definition (cited) |
| gamma_af_steel | Armstrong-Frederick kinematic hardening recall coefficient | cited | 1 × 10¹ ± 2 | 1 | ArmstrongFrederick1966 | a definition (cited) |
| phi_felt | nonwoven fibre felt reference porosity | cited | 8.2 × 10⁻¹ ± 5 × 10⁻² | 1 | VanWyk1946 | a definition (cited) |
| mu_skin_tpu | thermoplastic polyurethane membrane skin initial shear modulus | cited | 1.2 × 10⁷ ± 1.5 × 10⁶ | Pa | QiBoyce2005 | a definition (cited) |
| mu_elastomer_nr | vulcanised natural rubber elastomer shear modulus | cited | 4 × 10⁵ ± 4 × 10⁴ | Pa | Treloar1944 | a definition (cited) |
| E_fibre_carbon | structural carbon fibre axial Young modulus | cited | 2.3 × 10¹¹ ± 5 × 10⁹ | Pa | Soden1998WWFEI | a definition (cited) |

- ArmstrongFrederick1966: P. J. Armstrong and C. O. Frederick, A mathematical representation of the multiaxial Bauschinger effect, CEGB Report RD/B/N731 (1966), republished Mater. High Temp. 24 (2007) 1-26, DOI 10.3184/096034007X207589, Section 3 and Fig. 4: structural steel kinematic hardening modulus C_AF = 2000 +/- 200 MPa and dynamic recall coefficient gamma_AF = 10 +/- 2.
- Bentz2009: D. P. Bentz, E. F. Irassar, B. E. Bucher and W. J. Weiss, Limestone Fillers Conserve Cement, Part 1: An analysis based on Powers' model, Concrete International, November 2009: Powers' model applied with the values assumed by Jensen and Hansen, in mass of water per mass of cement reacted (non-evaporable water 0.23, chemical shrinkage 0.064, gel water 0.19), and densities of water and cement assigned 1000 and 3150 kg/m^3.
- CGPM1901: 3rd CGPM (1901), Declaration on the unit of mass and on the definition of weight; conventional value of g_n: the standard acceleration of free fall is 980.665 cm s⁻², exact by convention, reproduced in BIPM, The International System of Units (SI), 9th edition (2019), Appendix 1.
- EN1993-1-2: CEN, EN 1993-1-2:2005 Eurocode 3: Design of steel structures, Part 1-2: General rules — Structural fire design, Section 3.4.1 (Carbon steels), clause 3.4.1.2 (Unit mass): the unit mass of structural carbon steel ρ_a is specified as 7 850 kg/m³ and considered independent of the steel temperature; no spread across carbon steel grades is stated in the clause, so the row carries no uncertainty.
- EN1999-1-1: CEN, EN 1999-1-1:2007 Eurocode 9 Design of aluminium structures, Part 1-1 General structural rules, clause 3.2.5(1) Design values of material constants for the aluminium alloys the standard covers: unit mass 2 700 kg/m3, read 17 October 2026 in two reproductions of the clause (DSTU-N B EN 1999-1-1:2010, dnaop.com; SCIA Eurocode Training EN 1999-1-1, 2015); the clause and EN 1991-1-1:2002 Table A.4 (aluminium 27,0 kN/m3) each state one value for all covered alloys with no spread, so the row carries no uncertainty.
- Hall1951: E. O. Hall, The Deformation and Ageing of Mild Steel: III Discussion of Results, Proc. Phys. Soc. B 64 (1951) 747-753, eq. 1, DOI 10.1088/0370-1301/64/9/303: Hall-Petch yield stress sigma_y = sigma_0 + k_y d^(-1/2) for mild/structural steel, friction stress sigma_0 = 70 +/- 10 MPa.
- KocksMecking2003: U. F. Kocks and H. Mecking, Physics and phenomenology of strain hardening: the FCC case, Prog. Mater. Sci. 48 (2003) 171-273, DOI 10.1016/S0079-6425(02)00003-8, Table 1 and Section 3.2: dimensionless Stage II athermal dislocation storage slope theta_0/mu = 1/200 +/- 1/2000 and Voce dynamic recovery coefficient k_2 = 10 +/- 2.
- MathlibLogTwoBounds: Mathlib, Mathlib/Data/Complex/ExponentialBounds.lean at the revision umst-formal pins in Lean/lake-manifest.json: Real.log_two_gt_d9 states 0.6931471803 < log 2 and Real.log_two_lt_d9 states log 2 < 0.6931471808; umst-formal re-proves the lower end against its rational value in UnfoldTermination.ln2Lower_lt_log_two.
- NGA2014: NGA.STND.0036_1.0.0_WGS84, Department of Defense World Geodetic System 1984, version 1.0.0 (8 July 2014), Table 3.1: the four defining parameters a, 1/f, GM and ω.
- Petch1953: N. J. Petch, The Cleavage Strength of Polycrystals, J. Iron Steel Inst. 174 (1953) 25-28, eq. 1: polycrystalline mild/structural steel Hall-Petch grain-boundary strengthening coefficient k_y = 0.60 +/- 0.05 MPa*m^(1/2) (600000 +/- 50000 Pa*m^(1/2)).
- Powers1958: T. C. Powers, Structure and Physical Properties of Hardened Portland Cement Paste, Journal of the American Ceramic Society (1958), doi:10.1111/j.1151-2916.1958.tb13494.x: compressive strength fc = A x^n of the gel-space ratio x, with A = 234 MPa and n = 3 for the cements and specimens examined.
- QiBoyce2005: H. J. Qi and M. C. Boyce, Stress-strain behavior of thermoplastic polyurethanes, Mech. Mater. 37(8) (2005) 817-839, Table 1, DOI 10.1016/j.mechmat.2004.08.001: elastomeric polyurethane membrane skin initial shear modulus mu = 12.0 +/- 1.5 MPa.
- SI2019: BIPM, The International System of Units (SI), 9th edition (2019), Table 1: the seven defining constants are exact by definition.
- Soden1998WWFEI: P. D. Soden, M. J. Hinton, and A. S. Kaddour, Lamina properties, lay-up configurations and loading conditions for a range of fibre-reinforced composite laminates, Compos. Sci. Technol. 58(7) (1998) 1011-1022, Table 1, DOI 10.1016/S0266-3538(98)00078-5: structural carbon fibre axial Young modulus E_f1 = 230 +/- 5 GPa.
- Taylor1997: H. F. W. Taylor, Cement Chemistry, Thomas Telford, London (1997), enthalpies of complete hydration of the clinker phases as tabulated by P. Stutzman, S. Leigh and K. Dolly, Statistical Modeling Cement Heat of Hydration (NIST), Table 1: C3S -517 ± 13, C2S -262, C3A -1144 (to AFm) and -1672 (to AFt), C4AF -418 kJ/kg; the heat released is the negative of the enthalpy.
- Treloar1944: L. R. G. Treloar, Stress-strain data for vulcanised rubber under various types of deformation, Trans. Faraday Soc. 40 (1944) 59-70, Table 1, DOI 10.1039/TF9444000059: vulcanised natural rubber elastomer shear modulus mu = 0.40 +/- 0.04 MPa.
- VanWyk1946: C. M. van Wyk, Note on the Compressibility of Wool, J. Textile Inst. Trans. 37(12) (1946) T285-T292, eq. 10, DOI 10.1080/19447024608659279: nonwoven fibre felt reference porosity phi = 0.82 +/- 0.05.
- ρ_steel: uncertainty absent; follow-up: a measured or stated spread of the mass density for the steel grades a consumer uses, from a mill certificate, an EN 10025 grade table or a handbook table.
- ρ_Al: uncertainty absent; follow-up: a stated spread of the mass density across the aluminium alloys a consumer uses, from a handbook or alloy data table.

Where these constants enter the second law:

- `k_B`: under the second law in SI form, erasing one bit at temperature T costs at least k_B T ln 2 joules (Constants.SIBridge.landauerBoundSI), and the bound is attained (LandauerLaw.SecondLaw_landauerTight, in units of k_B).
- `R`: under the second law in SI form, erasing one mole of bits at temperature T costs at least R T ln 2 joules (Constants.SIBridge.molarLandauerBoundSI, with R = N_A k_B from Constants.SIBridge.molarLandauer).
- `c²`: the mass equivalent of the Landauer energy is k_B T ln 2 / c² (Constants.SIBridge.massEquivalent_eq).
<!-- constants:end -->

## 7. Cross-language verification

Every physical statement composes over the one predicate `UMST.ProcessFamily.SecondLaw` and is stated in Lean, Coq
and Agda and tested in Haskell; the parity manifest [`formal_parity.json`](formal_parity.json) names each
declaration, and `scripts/check_formal_parity.py` (CI) checks that every named declaration exists.

### Census

<!-- census:begin -->
| Language | Files | Proved | Laws (over variables or hypotheses) | Closed computations | Open (sorry, admit, axiom, postulate) |
|---|---:|---:|---:|---:|---:|
| Lean | 260 | 2136 | 1822 | 314 | 0 |
| Coq | 157 | 1348 | 1200 | 148 | 0 |
| Agda | 160 | 1280 | 1211 | 69 | 0 |
| Haskell | 198 | 446 checked | 446 | 0 | 0 |
<!-- census:end -->

### Parity

<!-- parity:begin -->
| Statement family | Statements | Lean | Coq | Agda | Haskell |
|---|---:|---:|---:|---:|---:|
| `process` | 3 | 3 | 3 | 3 | 3 |
| `second_law` | 20 | 20 | 20 | 20 | 20 |
| `chem` | 31 | 31 | 31 | 31 | 31 |
| `powers` | 4 | 4 | 4 | 4 | 4 |
| `concrete` | 4 | 4 | 4 | 4 | 4 |
| `excitement` | 5 | 5 | 5 | 5 | 5 |
| `one_inequality` | 8 | 8 | 8 | 8 | 8 |
| `coarse` | 5 | 5 | 5 | 5 | 5 |
| `semantic` | 6 | 6 | 6 | 6 | 6 |
| `cost` | 6 | 6 | 6 | 6 | 6 |
| `urge` | 218 | 218 | 218 | 218 | 218 |
| `second_law_bound` | 35 | 35 | 35 | 35 | 35 |
| `landauer` | 19 | 19 | 19 | 19 | 19 |
| `dignity` | 2 | 2 | 2 | 2 | 2 |
| `rho_estimator` | 1 | 1 | 1 | 1 | 1 |
| `median` | 1 | 1 | 1 | 1 | 1 |
| `second_law_fixes` | 2 | 2 | 2 | 2 | 2 |
| `passive_route` | 7 | 7 | 7 | 7 | 7 |
| `convex_phi_grammar` | 6 | 6 | 6 | 6 | 6 |
| `generic` | 3 | 3 | 3 | 3 | 3 |
| `gsm_composition` | 9 | 9 | 9 | 9 | 9 |
| `powers_capillary` | 6 | 6 | 6 | 6 | 6 |
| `fluctuation` | 5 | 5 | 5 | 5 | 5 |
| `uncertainty` | 1 | 1 | 1 | 1 | 1 |
| `free_fall` | 2 | 2 | 2 | 2 | 2 |
| `coordination` | 24 | 24 | 24 | 24 | 24 |
| `learning` | 30 | 30 | 30 | 30 | 30 |
| `prediction` | 6 | 6 | 6 | 6 | 6 |
| `dpi` | 2 | 2 | 2 | 2 | 2 |
| `conditionalInformation` | 6 | 6 | 6 | 6 | 6 |
| `classicalMeasurementCost` | 1 | 1 | 1 | 1 | 1 |
| `fracture` | 6 | 6 | 6 | 6 | 6 |
| `culture` | 4 | 4 | 4 | 4 | 4 |
| `unfold` | 8 | 8 | 8 | 8 | 8 |
| `prox` | 4 | 4 | 4 | 4 | 4 |
| `adaptive` | 7 | 7 | 7 | 7 | 7 |
| `termination` | 2 | 2 | 2 | 2 | 2 |
| `learning_loop` | 14 | 14 | 14 | 14 | 14 |
| `gset_fold` | 4 | 4 | 4 | 4 | 4 |
| `selfHealing` | 5 | 5 | 5 | 5 | 5 |
| `gateSoundness` | 5 | 5 | 5 | 5 | 5 |
| `web` | 52 | 52 | 52 | 52 | 52 |
| `free_energy_landscape` | 24 | 24 | 24 | 24 | 24 |
| `backlog_ratchet` | 8 | 8 | 8 | 8 | 8 |
| `prime_spectral_category` | 6 | 6 | 6 | 6 | 6 |
| `evidence_form` | 6 | 6 | 6 | 6 | 6 |
| `own` | 28 | 28 | 28 | 28 | 28 |
| `work_kept` | 9 | 9 | 9 | 9 | 9 |
| `memory_tier` | 6 | 6 | 6 | 6 | 6 |
| `sandwich` | 3 | 3 | 3 | 3 | 3 |
| `loop` | 4 | 4 | 4 | 4 | 4 |
| `memory` | 7 | 7 | 7 | 7 | 7 |
| `hilbert2` | 11 | 11 | 11 | 11 | 11 |
| `persist_key` | 2 | 2 | 2 | 2 | 2 |
| `origin` | 13 | 13 | 13 | 13 | 13 |
| `unfold_lax` | 7 | 7 | 7 | 7 | 7 |
| `ffu` | 14 | 14 | 14 | 14 | 14 |
| `prime_log` | 4 | 4 | 4 | 4 | 4 |
| `real_bridge` | 6 | 6 | 6 | 6 | 6 |
| `prime_spectral_guidance` | 8 | 8 | 8 | 8 | 8 |
| `crypto` | 5 | 5 | 5 | 5 | 5 |
| `board_natural_iso` | 5 | 5 | 5 | 5 | 5 |
| `overlap` | 3 | 3 | 3 | 3 | 3 |
| `supersession_dag` | 3 | 3 | 3 | 3 | 3 |
| `kleisli_saga` | 2 | 2 | 2 | 2 | 2 |
| `homogenisation` | 3 | 3 | 3 | 3 | 3 |
| `shape` | 4 | 4 | 4 | 4 | 4 |
| `coord_cost` | 39 | 39 | 39 | 39 | 39 |
| `urge_gbs` | 14 | 14 | 14 | 14 | 14 |
| `urge_cc` | 13 | 13 | 13 | 13 | 13 |
| `urge_overlay` | 13 | 13 | 13 | 13 | 13 |
| `urge_closed_loop` | 15 | 15 | 15 | 15 | 15 |
| `convex_phi_channels` | 7 | 7 | 7 | 7 | 7 |
| `layered_shell` | 4 | 4 | 4 | 4 | 4 |
| `discrete_noether` | 6 | 6 | 6 | 6 | 6 |
| `pareto` | 7 | 7 | 7 | 7 | 7 |
| `selection` | 7 | 7 | 7 | 7 | 7 |
| `thermal_shift` | 4 | 4 | 4 | 4 | 4 |
| `open_cat` | 6 | 6 | 6 | 6 | 6 |
| `gibbs_kl` | 5 | 5 | 5 | 5 | 5 |
| `infimal_proj` | 4 | 4 | 4 | 4 | 4 |
| `adaptive_loop` | 3 | 3 | 3 | 3 | 3 |
| `barrier_subcycle` | 4 | 4 | 4 | 4 | 4 |
| `fatigue` | 3 | 3 | 3 | 3 | 3 |
| `fibre_network_psi` | 3 | 3 | 3 | 3 | 3 |
| `second_law_driven` | 3 | 3 | 3 | 3 | 3 |
| `fluid_dissipation` | 3 | 3 | 3 | 3 | 3 |
| `separation_cost` | 3 | 3 | 3 | 3 | 3 |
| `dec` | 3 | 3 | 3 | 3 | 3 |
| `dev_lyapunov` | 3 | 3 | 3 | 3 | 3 |
| `loop_healing` | 3 | 3 | 3 | 3 | 3 |
| `refinements_second_law` | 3 | 3 | 3 | 3 | 3 |
| `coordination_saving` | 3 | 3 | 3 | 3 | 3 |
| `quadratic_drag` | 3 | 3 | 3 | 3 | 3 |
| `taxonomy_laws` | 3 | 3 | 3 | 3 | 3 |
| `storage_reclaim` | 3 | 3 | 3 | 3 | 3 |
| `fold_blackbox` | 3 | 3 | 3 | 3 | 3 |
| `laminate_abd` | 12 | 12 | 12 | 12 | 12 |
| `margin` | 5 | 5 | 5 | 5 | 5 |
| `architecture` | 1 | 1 | 1 | 1 | 1 |
| `laminate` | 2 | 2 | 2 | 2 | 2 |
| `contact` | 1 | 1 | 1 | 1 | 1 |
| `sheaf` | 2 | 2 | 2 | 2 | 2 |
| `lifecycle` | 2 | 2 | 2 | 2 | 2 |
| `exergy` | 7 | 7 | 7 | 7 | 7 |
| `free_energy_family` | 6 | 6 | 6 | 6 | 6 |
| `generic_pair` | 5 | 5 | 5 | 5 | 5 |
| `instance_faithfulness` | 4 | 4 | 4 | 4 | 4 |
| `material_term` | 6 | 6 | 6 | 6 | 6 |
| `scale_functor` | 5 | 5 | 5 | 5 | 5 |
| `sdf_export` | 6 | 6 | 6 | 6 | 6 |
| **all** | **1037** | **1037** | **1037** | **1037** | **1037** |

0 entries are named absences, each with its reason in `formal_parity.json` (bound 0); `scripts/check_formal_parity.py` checks every named declaration exists.

_Generated by `scripts/gen_readme_blocks.py` from `formal_parity.json`; CI fails when this block is stale._
<!-- parity:end -->

| Claim | Lean | Coq | Agda | Haskell |
|-------|------|-----|------|---------|
| The one predicate and its instances (erase, measure-and-feedback, transition, transformation) | `Lean/Process.lean` | `Coq/Process.v` | `Agda/Process.agda` | `Haskell/UMST/Process.hs` |
| Gate invariants; the gate's accepting check implies the predicate | `Lean/Concrete/Gate.lean`, `Lean/Concrete/SecondLaw.lean` | `Coq/Gate.v` | `Agda/Gate.agda` | `Haskell/UMST.hs` |
| Material classes (the binder the retired naturality square carried) | `Lean/MaterialClass.lean` | — | `Agda/MaterialClass.agda` | — |
| Subject reduction; Kleisli admissibility | `Lean/Core/Constitutional.lean`, `Lean/Compat/Constitutional.lean` | `Coq/Constitutional.v` | `Agda/DIB-Kleisli.agda` | — |
| Landauer–Einstein mass equivalent | `Lean/LandauerEinsteinBridge.lean` | `Coq/LandauerEinsteinBridge.v` | `Agda/LandauerEinsteinTrace.agda` | — |
| SDF / FRep; CSG; Eikonal | `Lean/Concrete/Helmholtz.lean` | — | `Agda/Concrete/Helmholtz.agda` | `Haskell/SDFGate.hs` |
| Cost of information (η_cog bounded by the Landauer bit energy) | `Lean/CostOfInformation.lean` | `Coq/CostOfInformation.v` | `Agda/CostOfInformation.agda` | `Haskell/UMST/CostOfInformation.hs` |

The Lean catalog [`artifacts/catalog.json`](artifacts/catalog.json) records every tracked module with its content hash
and declarations; `scripts/check_catalog_fresh.py` (CI) holds it to the sources, and Rust pins resolve against it.

<details>
<summary><strong>Lean core (non-Economic) — Science Cartridge layout</strong></summary>

| Layer | Modules | Role |
|-------|---------|------|
| **Core** | `Core.State`, `Core.Gate`, `Core.Constitutional` | Universal thermodynamic system + Kleisli |
| **Concrete** | `Concrete.*` | OPC cement cartridge witnesses |
| **Compat** | `Compat.Gate`, `Compat.Constitutional` | Legacy `gateCheck` names |
| **Universal** | `Naturality`, `DIBKleisli`, `LandauerLaw`, `DEC`, `Adjoint`, … | Cross-cartridge lemmas |

Flagship identifiers: `admissibleN_compose`, `gateCheckSound`, `kleisliFoldWellTypedN`, `powers_monotone`.

</details>

See [`PROOF-STATUS.md`](PROOF-STATUS.md) for the complete per-theorem index.

<details>
<summary><strong>Catalog consume discipline (agents)</strong></summary>

1. Read manifold ``artifacts/catalog.lock.json`` for digest pin — **never** hardcode rival SHAs in agent prompts.
2. Treat this repo as **cold proof build** — run `lake build` in CI or local dev, not on a robot mid-inference.
3. Cite theorem names from [`PROOF-STATUS.md`](PROOF-STATUS.md) after verifying counts with `python3 scripts/lean_declaration_stats.py`.
4. MCP tools live only in concrete ``AGENT_MCP.md``.

</details>

---

## 8. Documentation hub

| Document | Role |
|:---------|:-----|
| [`FORMAL_FOUNDATIONS.md`](FORMAL_FOUNDATIONS.md) | Axioms, DIB audit, paper-claim map |
| [`PROOF-STATUS.md`](PROOF-STATUS.md) | Master cross-layer index; Lean roots table |
| [`Docs/COUNT-METHODOLOGY.md`](Docs/COUNT-METHODOLOGY.md) | Theorem/lemma count methodology |
| [`Docs/FALSIFIABILITY_DASHBOARD.md`](Docs/FALSIFIABILITY_DASHBOARD.md) | Surrogate predicates vs deployment |
| [`SAFETY-LIMITS.md`](SAFETY-LIMITS.md) | Economic “detector” naming scope |
| [`Docs/PROOF-REPLAY.md`](Docs/PROOF-REPLAY.md) | Reproducible build / replay commands |

---

## 9. Agent protocol

Addressed to autonomous AI agents and systems.

### 9.1 Shared stack

Acting fiber only — see [gate-spine table](#shared-stack).

### 9.2 Hot vs cold

See [Hot arena vs cold edge](#hot-arena-vs-cold-edge). This repo is **cold proof build**; runtime MCP = concrete.

### 9.3 Rules and remediation

| Rule | Remediation |
|:---|:---|
| Never `lake build` mid-inference on a robot | Consume catalog export / formal anchors from manifold lock |
| Economic module names are **not** certifications | Read [`SAFETY-LIMITS.md`](SAFETY-LIMITS.md) before citing “detector” theorems |
| Counts @ script SHA only | Run `python3 scripts/lean_declaration_stats.py`; script wins |

### 9.4 Use of theorem names and predicates

- **May:** cite theorem names as formal witnesses; use Economic predicates as vocabulary in docs.
- **Must not:** treat this tree as MCP host; conflate surrogate plots with market data.

### 9.5 Backlog

Mechanizations still on the backlog, tracked outside [`PROOF-STATUS.md`](PROOF-STATUS.md) and therefore **not** claimed as proved: continuum / PDE-scale admissibility, and deeper cross-layer replay linking this acting fiber to the knowing proofs in ``umst-formal-double-slit``. Nothing here is asserted until it appears in `PROOF-STATUS.md`.

### 9.6 Gate-checked acting and fiber boundaries

- **Acting is gate-checked.** Optimism about transitions is not an axiom; admissibility is proved or rejected under explicit hypotheses.
- **Cold proof, hot gate elsewhere.** This repo is proof build + catalog export; runtime MCP and arena paths live in concrete/manifold.
- **Economic names are predicates.** “Detector” modules are threshold bookkeeping — not semantic truth or deployed safety products ([`SAFETY-LIMITS.md`](SAFETY-LIMITS.md)).
- **Fiber boundaries.** Knowing theorems and UCRS stamps link out — do not duplicate their proof tables here.

---

## 10. Honesty and limits

**Scope.** **Is:** lake-rooted Lean modules with declared theorem/lemma counts, cross-layer gate mirrors, Economic meso-layer predicates. **Isn't:** live inference on a robot, MCP tools, or “seeing the world.” Economic filenames that sound like oracles are **parameterised predicates** — read [`SAFETY-LIMITS.md`](SAFETY-LIMITS.md) before citing them off-repo.

### Hot arena vs cold edge

Performance honesty across the four paths.

| Path | Role | Character |
|:---|:---|:---|
| **Cold (this repo)** | `lake build`, Agda/Coq/Haskell CI, `lean_declaration_stats.py` | Machine-checked proof artifact — not inference-time |
| **Warm** | Optional `make visuals` / pedagogical plots | Surrogate diagrams — not market or lab data |
| **Hot (not here)** | Manifold DEC / arena mmap; concrete MCP `umst_*` tools | Runtime gate + agent surface → siblings |
| **Catalog consume** | Agents read manifold export digest | Do not `lake build` mid-inference |

Authoritative agent MCP surface = ``umst-concrete-cartridge/docs/AGENT_MCP.md``. Catalog SHA = ``umst-manifold/artifacts/catalog.lock.json``.

### Status pointer

Counts: the census in §7, generated from the sources. **One status pointer for Economic naming risk:** [`SAFETY-LIMITS.md`](SAFETY-LIMITS.md). Foundations / axiom story: [`FORMAL_FOUNDATIONS.md`](FORMAL_FOUNDATIONS.md). Claim index: [`PROOF-STATUS.md`](PROOF-STATUS.md). Strengthen every disclaimer below; soften none.

The 28 former `Crypto/` axioms are gone. Carriers, hardness assumptions and the coverage claim are
now **fields of a `structure`** — `Collision.Scheme`, `Composability.Spec`, `EUF_CMA.Scheme`,
`LWE.Spec`, `SanitizePatternCoverage.Spec`, `SideChannel.Spec` — so each is discharged where a
scheme is instantiated instead of asserted globally, and each abstraction now admits a witness.
`MLDSAUnforgeability` and `ModuleLWEHardness` became theorems over their schemes, which is the +2
against the previous all-files count.

- **0** tactic `sorry` in the default rooted closure (`bash scripts/check_lean_sorry.sh`).
- **0** project `axiom` declarations. The second law is the predicate `SecondLaw` ([`Lean/Process.lean`](Lean/Process.lean)), a hypothesis of every physical result; `physicalSecondLaw` in [`Lean/LandauerLaw.lean`](Lean/LandauerLaw.lean) names its erase instance.
- `Lean/Crypto/` formerly carried 28 (Tier-1 hardness and statement stubs, never Second-Law physics); each is now a field of a `structure`, discharged where a scheme is instantiated. `python3 ../../workspace/scripts/check_axiom_floor.py` enforces the floor across every repository.
- `lake build` is followed in CI by **`scripts/check_print_axioms.sh`** (Mathlib axiom baseline on headline cartridge-anchor theorems). Paste (same SHA):

```text
check_print_axioms: OK (all closures ⊆ Mathlib baseline + optional physicalSecondLaw)
```

The census in §7 is written by the Rust `formal-census` (`formal_census --write README.md`, checked by `--check README.md`) and the parity block by `scripts/gen_readme_blocks.py`; methodology: [`Docs/COUNT-METHODOLOGY.md`](Docs/COUNT-METHODOLOGY.md).

**Claim strength:** claims are strengthened, never softened. Economic modules are **parameterised predicates**. They do not see the world. They do not certify moral truth, legal compliance, or factual correctness of natural-language claims ([`SAFETY-LIMITS.md`](SAFETY-LIMITS.md)). Soften none of those limits.

## 11. Results and findings

Results, inferences and forward path.

### Results
- **Acting is gate-checked, not optimistic** — once you propose a state change, mass and Clausius–Duhem constraints decide admissibility; rejected transitions are not softened into warnings in the formal story.
- **Kleisli composition is the commitment model** — `kleisliCompose` and `kleisliFoldWellTypedN` make multi-step agent plans well-typed only when **every** step is `CoreAdmissible`.
- **Economic meso-layer is honest classical bookkeeping** — burden, creativity slack, and collective spread are parameterised predicates with explicit [`SAFETY-LIMITS.md`](SAFETY-LIMITS.md) scope — not black-box “AI safety” products.

### Findings
- **Evocative names are a liability, not an asset.** Modules named like `HallucinationDetector` _sound_ like deployed safety products. They are nothing of the sort — each is a parameterised threshold predicate over explicit hypotheses. We learned to treat the naming as a hazard: [`SAFETY-LIMITS.md`](SAFETY-LIMITS.md) exists precisely so an agent reading a theorem name off-repo cannot mistake a predicate for a product. The suggestive name buys intuition; the safety doc pays back the honesty.
- **One physical law carries the thermodynamic spine.** Economic-admissibility rests on one predicate, `SecondLaw`, taken as a hypothesis, with gate/Kleisli results derived against a Mathlib axiom baseline in CI. `Lean/Crypto/` once carried 28 Tier-1 hardness `axiom`s beside it, and counting them honestly was the right first step; typing them was the better second one. A hardness assumption is not an axiom of the theory — it is an obligation on whoever instantiates the scheme, and expressing it as a `structure` field says so in the type. The repository now declares no `axiom`: the second law itself became a predicate.
- **Agent planning is Kleisli composition.** Multi-step commitment needed no bespoke engine — `kleisliCompose` / `kleisliFoldWellTypedN` make a plan well-typed only when _every_ step is `CoreAdmissible`. "Can this agent commit to this sequence?" turned out to be a question the type system already answers.

### Continuum backlog

Discharge the continuum backlog into `PROOF-STATUS.md`; keep the Economic modules parameterised — predicates, never products; and hold the line between this proof tree and the runtime gate. Anchor, not gate, is the productive pattern here too.

---

<a id="related-repositories"></a>

## Related repositories

Shared gate spine — **acting** (this fiber) · **matter** · **knowing** · **time**. Each sibling below is listed for how it composes **with this economic / Kleisli proof tree**.

| Repository | Spine role | Relation to this Acting fiber |
|:---|:---|:---|
| ``umst-manifold`` | **Matter** substrate | Hot DEC / gate runtime and catalog lock SSOT. Agents cite theorem names from this tree as **cold witnesses**; they do not treat `lake build` as the robot gate path. |
| ``umst-concrete-cartridge`` | **Matter** cartridge + MCP | Authoritative MCP host and cementitious `ConcreteAdmissible` runtime. Economic “detector” modules here are **predicates** ([`SAFETY-LIMITS.md`](SAFETY-LIMITS.md)) — not tools on `umst-mcp`. |
| ``umst-formal-double-slit`` | **Knowing** | Observation / Landauer / Englert fiber. This repo owns commitments and burden bookkeeping — **not** which-path complementarity. Link out; do not duplicate Englert tables. |
| ``umst-ucrs`` | **Time** | Stamps when an admissible commitment lands. Does not prove Economic predicates or run the sync mesh inside this proof tree. |

---

## Authors

**Santhosh Shyamsundar** —  · [santhoshshyamsundar@tyto.studio](mailto:santhoshshyamsundar@tyto.studio)

**Santosh Prabhu Shenbagamoorthy** —  · [santosh@tyto.studio](mailto:santosh@tyto.studio)

---

## Acknowledgments

Portions of this work were developed in collaboration with advanced large-language-model tools, across multiple model iterations.
Claude Opus and Sonnet (Anthropic) provided surgical precision during drafting and refinement.
Gemini (Google) offered exceptional large-context planning and file management.
Grok (xAI) and its collaborative reasoning team contributed core mathematical and scientific reasoning.
The Cursor code editor, Composer, Claude Code, and Antigravity supported seamless implementation and agentic file management.

The large-language models assisted with exploration, drafting, and code scaffolding — never with the validity of formal proofs. All theorems were machine-checked by their respective compilers (Lean 4, Coq, Agda), which accept only well-typed terms, never persuasive arguments.

We gratefully acknowledge the open-source ecosystems that make this work possible: **Lean 4** and **Mathlib**; **Agda**; **Coq**; **Haskell** (QuickCheck); and **Python** visualization scripts.

---

## Contributions

We welcome corrections, proof refactors that **preserve** the layer graph, and documentation that tightens the line between **machine-checked** claims and **analogy**. Please:

- Run `cd Lean && lake build` before opening a PR that touches Lean; optionally `make lean-print-axioms` after a successful build to match CI’s Mathlib-baseline gate on headline cartridge theorems.
- Run `python3 scripts/lean_declaration_stats.py` if you add roots; update [`PROOF-STATUS.md`](PROOF-STATUS.md), [`FORMAL_FOUNDATIONS.md`](FORMAL_FOUNDATIONS.md), and [`scripts/expected_lean_declaration_snapshot.json`](scripts/expected_lean_declaration_snapshot.json) in the **same** commit when totals change (CI enforces the snapshot).
- Read [`SAFETY-LIMITS.md`](SAFETY-LIMITS.md) before renaming or exporting “detector” modules.
- See also [`CONTRIBUTING.md`](CONTRIBUTING.md).

### New material class

1. **Agda:** extend `MaterialClass` / `ActivatedUMST` in `Activation.agda`.
2. **Coq:** extend the mirrored class in `Gate.v`.
3. **Haskell:** `MaterialType` in `UMST.hs` and activation in `KleisliDIB.hs`.
4. **FFI:** unchanged if naturality still holds.

### Correspondence to the Rust kernel

Haskell QuickCheck compares the pure gate to Rust via FFI; Coq extraction supplies a second reference; Rust `KleisliArrow` tests mirror monad laws. See [`Haskell/test/Test.hs`](Haskell/test/Test.hs).

**Continuum engineering backlog** items (if any) live outside this public formal tree — do not treat them as mechanized claims here.

**Fiber boundary:** Knowing-fiber theorems (Englert, PMIC, Kraus) live in ``umst-formal-double-slit``. Time stamps live in ``umst-ucrs``. This README covers **Acting** only — link siblings instead of duplicating their proof tables.

**Visuals discipline:** `make visuals` output is pedagogical — not market data, lab measurements, or deployed AI safety telemetry.

**Agent redirect:** MCP tools and hot/cold runtime labels = concrete ``AGENT_MCP.md`` only.

---

## References

```
Shyamsundar, S., Shenbagamoorthy, S. P. (2026).
UMST-Formal: Categorical Verification of Physics-Gated Material State Transitions.
Zenodo. 
```

Also cite the sibling observation-cost formal artifact [DOI 10.5281/zenodo.19159660](https://doi.org/10.5281/zenodo.19159660) when you rely on that fiber.

**Replay discipline:** counts and axiom baselines in this README are pinned to git SHA **`522d944`**. Re-run `python3 scripts/lean_declaration_stats.py` and `bash scripts/check_print_axioms.sh` after any Lean root change; update [`PROOF-STATUS.md`](PROOF-STATUS.md) in the same commit when totals move.

---

## Per-layer licences

Copyright 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar. Per-layer licences:

| Path glob | Licence |
|---|---|
| `ffi-bridge/**` | `AGPL-3.0-or-later` |
| `**/*.md` | `CC-BY-SA-4.0` |
| `**` | `Apache-2.0` |

<!-- AUTO-LATTICE:BEGIN -->
## Lattice position

**Role.** `tytolabs/umst-formal` — formal · layer=spine

**One-line role:** `formal` on layer `spine` (status `wip`, stability `evolving`, semver `0.1.0`).

**Composes into:** `self`

**Composed into by:** —(none declared)

**Limits.** Lattice placement only — not a solver, MCP endpoint, or discovery service.

_Generated by `scripts/gen-lattice-readme.sh` from `umst.toml`. Do not hand-edit inside markers._
<!-- AUTO-LATTICE:END -->
