# Erdős Problem 929 — Trivial Upper Bound (`Erdos929.erdos_929.variants.trivial_upper`)

A Lean 4 formalization of the upper bound $S(k) \le k + 1$ (Erdős, 1976), corresponding to `Erdos929.erdos_929.variants.trivial_upper` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/929.lean).

## Formalized Statement

- **Target theorem**: `Erdos929.erdos_929.variants.trivial_upper`
  ```lean
  theorem erdos_929.variants.trivial_upper (k : ℕ) : S k ≤ k + 1
  ```
- **Shared definitions**: `Erdos929.AllHaveSmallPrimeFactor`, `Erdos929.S`, and the natural density predicates `Set.partialDensity`, `Set.HasDensity`, `Set.HasPosDensity`.

## Proof Summary

1. **Periodicity**: The set $T = \{n \in \mathbb{N} \mid \forall i \in [1, k],\, \exists p \le k + 1 \text{ prime},\, p \mid n + i\}$ is periodic modulo $P = (k + 1)!$, since every prime $p \le k + 1$ divides $(k + 1)!$.
2. **Nonemptiness in $[0, P)$**: For $k = 0$, $0 \in T \cap [0, 1)$; for $k \ge 1$, $1 \in T \cap [0, (k + 1)!)$ since every $1 + i \in [2, k + 1]$ has a prime factor $\le k + 1$.
3. **Exact density**: Any nonempty periodic subset of $\mathbb{N}$ with period $P > 0$ and $c = |T \cap [0, P)| \ge 1$ has natural density $c / P > 0$, established via a direct block count and squeeze argument. Hence $T$ has positive density and $S(k) \le k + 1$.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0` with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- **`Solution.lean`**: compiles cleanly with 0 errors, 0 warnings, and 0 `sorry`, using only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **`Challenge.lean`**: retains the declaration `sorry` placeholder per Palomar Comparator specification and matches `Solution.lean` with 0 `pp.all` diff.

## Reference

- P. Erdős, *Problems and results on number theoretic properties of consecutive integers and related questions*, Proc. Fifth Manitoba Conf. Numer. Math. (1976), 25–44.
- [erdosproblems.com/929](https://www.erdosproblems.com/929)

Hong Haomiao (@dumbjack) directed the project, established the research selection criteria and maintains the repository. Gemini Neon generated and refined the Lean formalization. The proof was mechanically checked using Lean 4 and Mathlib. No independent human review of the mathematical proof is claimed.
