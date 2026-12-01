<img src="assets/icon.svg" width="64" height="64" alt="">

# A cross-prime obstruction to $\mathbb{N}$-rational diagonals and a conjecture of Garrabrant and Pak

<details>
<summary><strong>AI assistance disclosure</strong></summary>

This project was developed with assistance from AI systems: GPT-6.2 Astra Ultra was used for proof discovery and Lean 4 formalization, Claude Fable 5.2 for independent adversarial mathematical auditing, and Gemini 4 Neon for coordination, blueprint and paper construction, and verification.

All steps of the general cross-prime $\mathbb{N}$-rational diagonal obstruction theorem and its Catalan, Fuss–Catalan, ballot, and Motzkin corollaries are formalized end-to-end in Lean 4 with Mathlib, with zero `sorry` placeholders and zero axioms beyond standard Lean foundations (`propext`, `Classical.choice`, and `Quot.sound`). The external deduction from membership exclusion in $\mathcal{D}$ to irrational tile-counting functions $\mathcal{F}$ cites Garrabrant and Pak's Main Theorem 3.4 ($\mathcal{F} = \mathcal{D} = \mathcal{B}$, specifically $\mathcal{F} \subseteq \mathcal{D}$). The complete Lean 4 formalization repository is publicly available at <https://github.com/zouxuoz/garrabrant-pak-catalan-conjecture>.

The author directed the project and takes full responsibility for the correctness of all definitions, claims, proofs, artifacts, and presentation.

</details>

A self-contained Lean 4 formalization and LaTeX preprint/blueprint
proving an elementary **cross-prime obstruction** to complete main diagonals of
multivariate $\mathbb{N}$-rational formal power series, resolving
**Garrabrant and Pak's Conjecture 4.6** (`arXiv:1407.8222`; Problem A28 in
R. P. Stanley's *Catalan Numbers*, Cambridge University Press, 2015).

## Main results

1. **General cross-prime $\mathbb{N}$-rational diagonal obstruction** (`not_eventually_nrational_diagonal`, `not_nrational_diagonal`):
   If $a : \mathbb{N} \to \mathbb{N}$ satisfies $1 \le a_n \le C^n$ for all large $n$,
   and there is an integer sequence $e : \mathbb{N} \to \mathbb{Z}$ with
   $a_{pm} \equiv e_m \pmod p$ for all $m \ge 1$ and infinitely many primes $p$ while
   $e_m / a_m \to \infty$, then $(a_n)$ is **not** eventually equal to the complete main
   diagonal of any $\mathbb{N}$-rational formal power series in any finite number of
   variables (in particular, $(a_n) \notin \mathcal{D}$).
2. **Catalan numbers, Garrabrant–Pak Conjecture 4.6, and Stanley Problem A28** (`catalan_not_nrational_diagonal`,
   `catalan_not_eventually_nrational_diagonal`):
   Since $C_{pm} \equiv \binom{2m}{m} = (m+1)C_m \pmod p$ for every prime $p$ and $m \ge 1$,
   the Catalan sequence $(C_n)$ does not lie in $\mathcal{D}$ (even after finitely many changes).
   Combined with Garrabrant and Pak's Main Theorem 3.4 ($\mathcal{F} = \mathcal{D} = \mathcal{B}$
   in `arXiv:1407.8222`), this resolves Conjecture 4.6 (Problem A28 in Stanley's
   *Catalan Numbers*, 2015): the Catalan numbers are not an irrational tile-counting
   function ($(C_n) \notin \mathcal{F}$) and not in their positive binomial multisum class
   ($(C_n) \notin \mathcal{B}$).
3. **Additional combinatorial corollaries** (all formalized end-to-end in Lean 4):
   - **Fuss–Catalan numbers** $C_r(n) = \frac{1}{(r-1)n+1}\binom{rn}{n}$ for every $r \ge 2$
     (`fussCatalan_not_eventually_nrational_diagonal`).
   - **Ballot differences** $B_k(n) = \binom{2n}{n} - \binom{2n}{n+k}$ for every $k \ge 1$
     (`ballot_not_eventually_nrational_diagonal`).
   - **Motzkin numbers** $M_n = \sum_{j=0}^{\lfloor n/2\rfloor}\binom{n}{2j}C_j$
     (`motzkin_not_eventually_nrational_diagonal`).

## Proof overview

The proof combines four elementary ingredients:
1. **Kleene–Schützenberger unit-edge normal form** (`Core.Automaton`): every
   $\mathbb{N}$-rational series is realized by a finite-state directed multigraph whose
   edges each carry a single variable $x_i$ (no $\varepsilon$-transitions).
2. **Multi-denominator Cartier numerator lifting** (`Obstruction.CartierLift`):
   $\Lambda_0(P/Q) = \Lambda_0(P Q^{p-1})/Q \pmod p$ traps numerators inside the Newton
   polytope $\mathrm{Newt}(Q)$ for large $p$, and lifts the cross-prime congruence
   to a fixed rational linear combination over $\mathrm{Newt}(Q_V) \cap \mathbb{N}^k$
   (proved via an augmented minor in the paper and fraction-free pivot elimination in Lean).
3. **Exact-support inclusion-exclusion and MacMahon's Master Theorem** (`Obstruction.MacMahon`):
   partitioning walks by exact edge support keeps an active witness walk $T$ on every
   retained support $U$ and unreduced denominators $Q_V = \det(I - M_V)$, and identifies
   $[z^s] Q_V^{-1}$ with balanced edge-queue families on $V$ (proved via a
   Foata–Zeilberger involution in the paper and first-edge cofactor induction in Lean).
4. **BEST / last-exit Euler-tour queue injection** (`Obstruction.QueueInjection`):
   every nonzero column $W_b(n) = [z^{n\mathbf{1}-b}] Q_V^{-1}$ injects into accepted
   walks of weight $(n+t)\mathbf{1}$ via a fixed balanced filler $J$ and witness walk $T$,
   yielding $e_m \le K \max_{0 \le t \le T_0} a_{m+t}$ and contradicting $e_m / a_m \to \infty$
   against $1 \le a_n \le C^n$.

## Build and verify

Install `elan`; the repository pins the Lean 4 toolchain (`lean-toolchain`) and
Mathlib revision (`lake-manifest.json`). From the repository root:

```sh
lake exe cache get
lake build
lake --wfail test
lake lint
./scripts/policy.sh
```

To build and verify the standalone preprint PDF and web blueprint:

```sh
pip install -r blueprint/requirements.txt
leanblueprint pdf
leanblueprint web
lake exe checkdecls blueprint/lean_decls
python3 scripts/source_links.py --check
python3 scripts/check_blueprint.py
```

Or run `./scripts/verify_all.sh` to execute every check sequentially.

## Project guide

- [Architecture](ARCHITECTURE.md): layer dependencies, proof boundaries, and validation gates.
- [Contributor instructions](AGENTS.md): rules for changes.
- [Preprint source](blueprint/src/print.tex) and [chapters](blueprint/src/chapter).
- [Lean library](GarrabrantPakCatalan) and [test/axiom snapshots](GarrabrantPakCatalanTests).
