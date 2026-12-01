# Architecture

Normative contracts for the `garrabrant-pak-catalan-conjecture` Lean 4 formalization
and standalone LaTeX blueprint/preprint. The blueprint (`blueprint/src/`) owns the
mathematical exposition; [CI](.github/workflows/ci.yml) runs the validation gates below.

## Dependencies

The Lean library `GarrabrantPakCatalan` is partitioned into three strict layers:

| Lean layer | May import project layers |
| --- | --- |
| `Core` | `Core` |
| `Obstruction` | `Core`, `Obstruction` |
| `Corollaries` | `Core`, `Obstruction`, `Corollaries` |

Module overview:

- `GarrabrantPakCatalan.Core`:
  - `Defs`: `ℕ`-rational formal power series `IsNRational` (class $\mathcal{R}_k$ of
    Garrabrant–Pak, arXiv:1407.8222, §3.2), proper Kleene star `nrationalStar`,
    complete main diagonal `mainDiagonal`, classes `IsNRationalDiagonal` ($\mathcal{D}$)
    and `IsEventuallyNRationalDiagonal`, finite-state unit-edge automata `UnitAutomaton`,
    walks (`Walk`, `walkCount`, `exactWalkCount`), monomial adjacency matrices
    `adjMatrix`, Newton-polytope lattice membership `InNewtonPolytope`, and balanced
    edge-queue families (`BalancedQueue`, `balancedQueueCount`).
  - `Automaton`: Kleene–Schützenberger equivalence (`isNRational_iff_exists_unitAutomaton`)
    between inductive `ℕ`-rational series and finite-state single-variable weighted
    automata without $\varepsilon$-transitions.
- `GarrabrantPakCatalan.Obstruction`:
  - `CartierLift`: multivariate Cartier operator `cartier0`, Newton polytope finiteness,
    convex-hull equivalence (`inNewtonPolytope_iff_mem_convexHull`), support trapping
    (`newton_support_trapping`, via Dickson's lemma), and the multi-denominator
    Numerator Lifting Lemma (`numerator_lifting_lemma`, via fraction-free pivot
    elimination) lifting cross-prime congruences to a fixed rational linear combination
    over Newton-polytope lattice points.
  - `MacMahon`: exact-support inclusion-exclusion (`exactWalkCount_eq_alternating_sum`),
    unreduced Cramer representation (`walkCount_eq_coeff_adjugate_mul_inv`), MacMahon's
    Master Theorem for balanced edge-queue families (`macMahon_balancedQueue`, via
    first-edge recurrence and edge-subset cofactor induction), and determinant support
    inclusion (`det_one_sub_adjMatrix_support_balanced`).
  - `QueueInjection`: balanced-queue filler construction (`exists_balancedQueue_filler`),
    the queue-interleaving walk injection (`last_exit_queue_injection`) bounding
    each shifted inverse-determinant column by a fixed shift of the diagonal, and the
    pure arithmetic exponential-growth shift contradiction (`exponential_shift_contradiction`).
  - `MainTheorem`: assembly of the four pillars into the General Cross-Prime
    `ℕ`-Rational Diagonal Obstruction Theorem (`not_eventually_nrational_diagonal` and
    `not_nrational_diagonal`).
- `GarrabrantPakCatalan.Corollaries`:
  - `FussCatalan`: divisibility and Lucas congruence for Fuss–Catalan numbers
    $C_r(n) = \frac{1}{(r-1)n+1}\binom{rn}{n}$ ($r \ge 2$), proving
    `fussCatalan_not_eventually_nrational_diagonal`,
    `catalan_not_eventually_nrational_diagonal`, and `catalan_not_nrational_diagonal`
    (for Mathlib's `catalan`).
  - `Ballot`: ballot differences $B_k(n) = \binom{2n}{n} - \binom{2n}{n+k}$ ($k \ge 1$),
    proving `ballot_not_eventually_nrational_diagonal`.
  - `Motzkin`: Motzkin numbers $M_n$ via the odd-prime congruence $M_{pm} \equiv T_m \pmod p$
    to central trinomial coefficients and the elementary inequality
    $(m+1) M_m \le 3 T_m$, proving `motzkin_not_eventually_nrational_diagonal`.

Library files never import `GarrabrantPakCatalanTests` or layer umbrellas; umbrellas
(`GarrabrantPakCatalan.lean`, `GarrabrantPakCatalan/Core.lean`,
`GarrabrantPakCatalan/Obstruction.lean`, `GarrabrantPakCatalan/Corollaries.lean`)
contain only `import` statements. Policy rejects bare `import Mathlib`, `sorry`, `admit`,
custom axioms, and `native_decide` outside tests. `scripts/policy.sh` enforces source
and layer rules.

## Proof boundaries

Every step of the general cross-prime `ℕ`-rational diagonal obstruction theorem and of
the Catalan, Fuss–Catalan, ballot, and Motzkin corollaries is formalized end-to-end in
Lean 4 with zero `sorry`s and zero custom axioms (`#print axioms` depends only on
`propext`, `Classical.choice`, and `Quot.sound`).

External scope attribution:
- What is formalized unconditionally in Lean 4 is membership exclusion from $\mathcal{D}$
  (and even from sequences eventually equal to an element of $\mathcal{D}$), following
  Garrabrant–Pak (arXiv:1407.8222, §3.2) and allowing $k = 0$ as well as $k \ge 1$
  (which adds only constant sequences already present at $k = 1$).
- Resolving Garrabrant–Pak Conjecture 4.6 as stated for irrational tile-counting
  functions ($\mathcal{F}$) combines our unconditional theorem `catalan_not_nrational_diagonal`
  ($C_n \notin \mathcal{D}$) with Garrabrant–Pak Main Theorem 3.4 ($\mathcal{F} = \mathcal{D} = \mathcal{B}$,
  specifically the inclusion $\mathcal{F} \subseteq \mathcal{D}$), which is cited in the
  paper rather than re-formalized in Lean.

## Validation

Run the Lean build, test, lint, and policy gates sequentially:

```sh
lake build
lake --wfail test
lake lint
./scripts/policy.sh
```

For PDF and web blueprint validation:

```sh
pip install -r blueprint/requirements.txt
leanblueprint pdf
leanblueprint web
lake exe checkdecls blueprint/lean_decls
python3 scripts/source_links.py --check
python3 scripts/check_blueprint.py
```

Or run the full end-to-end verification script `./scripts/verify_all.sh`.
Outputs are `blueprint/print/print.pdf` and `blueprint/web/index.html`.
