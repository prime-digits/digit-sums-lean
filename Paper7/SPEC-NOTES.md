# SPEC-NOTES — ReadB/Spec.lean against readb-paper.tex (v1.1, 17 Dec 2026)

Frozen 20 Dec 2026, before any proof. Paper line numbers are those of
`series/READB-NOVELTY/paper-v1.1/readb-paper.tex`.

| Lean (Spec.lean) | Paper | Match / deliberate choice |
|---|---|---|
| `Word n := Fin n → Bool` | l.50 "Boolean variables x_1..x_n", x ∈ {0,1}^n | 0-based indices; immaterial. |
| `Lit n` (`var`, `val`), `Lit.holds` | l.50 "literal x_i or ¬x_i"; true at x | `val = true` is x_i, `false` is ¬x_i. |
| `Edge n m` (`src`, `dst`, `lab : Option Lit`) | l.50 "every edge either is unconditional or is labelled by a literal" | `none` = unconditional. |
| `IsWalk E u w v` | l.50 "source-to-sink path" | A directed walk through edges of `E`. In an acyclic graph walks are paths. |
| `BP n` (`m`, `edges : List`, `source`, `sink`, `acyclic`) | l.50 "finite directed acyclic graph with a source and a sink" | Vertices `Fin m`. Edges are a **list**, so parallel edges are allowed and counted in the size (the most general reading; a lower bound for multigraphs implies one for simple graphs). `acyclic`: no nonempty closed walk. Source = sink is not excluded (the paper does not exclude it). |
| `BP.size = m + edges.length` | l.50 "size is the number of vertices plus the number of edges" | Exact. |
| `lits w`, `cost w = (lits w).length` | l.50 "cost of a path is its number of labelled edges, counted with repetition" | Exact. |
| `BP.AcceptingPath B x w` | l.50 "accepting path for x if every literal on it is true at x" | Exact. |
| `BP.Accepts` | l.50 "accepts x if x has an accepting path" | Exact. |
| `Consistent w` | l.50 "never tests both x_i and ¬x_i" | Exact. |
| `BP.SemanticReadB B b` | l.60 "along every consistent source-to-sink path no variable is tested more than b times" | Exact. |
| `Term n := Finset (Lit n)`, `Term.Consistent` | l.76 "set of literals containing no complementary pair" | Consistency is a separate predicate; `RectStatement` assumes it for every term (as the paper does by definition). |
| `Term.tested`, `Term.width` | l.76 "tested set … width is the size of that set" | Exact. |
| `Term.Sat`, `DNF n := Finset (Term n)`, `DNF.Sat`, `inter` | l.76 "DNF is a finite set of terms, satisfied by a word if one of its terms is"; l.120 intersection | Exact. |
| `rectWord`, `HasRect S D` | l.76 rectangle: disjoint nonempty A,B ⊆ [n], word ξ, lists 𝒴 ⊆ {0,1}^A, 𝒵 ⊆ {0,1}^B of distinct fillings; leg size min(|𝒴|,|𝒵|) | `Y : Finset (A → Bool)` makes fillings distinct automatically. "contains a rectangle of leg size ≥ D" = `D ≤ |Y| ∧ D ≤ |Z|` with all words in `S`. `D` real so `e^{cn}` can be used directly. |
| `bitsPoly`, `bitsNat`, `seg`, `xorBlocks` | l.539 "read … as integers in binary", "coefficients", "exclusive-or of the blocks" | **Under-specified in the paper (bit order).** Choice: integers D, β most-significant bit first; polynomial/field coefficients least-significant first (bit j ↦ y^j); "first β coefficients" = coefficients of y^0..y^{β-1}. The proof of thm:main does not depend on these orders. |
| `InP u` | l.539 Definition of 𝒫 | ℓ = `Nat.clog 2 (N+1)` = ⌈log₂(N+1)⌉. `n = (N-2ℓ)/(2s)` together with `2ℓ ≤ N` is "largest n with 2ℓ+2sn ≤ N" (no such n ≥ 0 if 2ℓ > N: reject). Rejection conditions D<2, n<1, β∉[1,n] are the conjuncts. g = y^n + (lower bits); a_i = bits at 2ℓ+n+in; blocks at 2ℓ+n+D²n+pn, p<s; reduction `%ₘ g` (g monic, so always defined; also when g is reducible, as the paper says). Total length used is 2ℓ+n+D²n+sn = 2ℓ+2sn ≤ N. |
| `MainStatement P` | l.53 thm:main | "fixed C ≥ 1" real; ∃ c_C > 0; "for all sufficiently large N" = ∃ N₀ ∀ N ≥ N₀; hypotheses (accepts exactly the length-N words of P; each such word has an accepting path of cost ≤ CN); conclusion size ≥ exp(c_C N). Words of length N are `List.ofFn x`. |
| `ReadBStatement P` | l.63 cor:readb | Same with semantic read-b instead of the short-path hypothesis. The paper's extra clause "c_b = c_C at C = b" is proved as the lemma `readb_of_main` (which uses exactly the constant of `MainStatement` at C = b). |
| `RectStatement` | l.79 thm:rect | "fixed L ≥ 1" real (it is used with L = 8C); ∃ integer k ≥ 2, real c > 0, n₀. Width ≤ Ln/k as reals. Density hypothesis `2^n e^{-cn} ≤ |∩F|`. Conclusion: rectangle of leg size ≥ e^{cn}. |
| `DensityStatementBP` | l.85 thm:density | Integer D ≥ 2, log D ≤ ε n; f with no rectangle of leg size ≥ D in its yes-instances; every **sound** program (accepts only yes-instances) of size ≤ e^{εn}: fewer than 2^n e^{-εn} inputs have an accepting path of cost ≤ Cn. |

## Not in the spec (stated plainly, not silently)

1. **Polynomial-time decidability of 𝒫** (thm:main says "decidable in polynomial time"). The spec
   defines 𝒫 explicitly (`InP`), which is stronger than existence, but the polynomial-time claim is
   not formalised (it would need a machine model; `complexitylib` is available in the project if this
   is wanted later). It is routine (polynomial arithmetic over 𝔽₂ of degree < N).
2. **Circuit half of thm:density** (unfolded proofs in circuits). Only the branching-program half is
   specified; thm:main and cor:readb use only that half.
3. thm:sat (promised 3-SAT), Lemma lem:jsize / cor:jukna (Jukna's model) — outside lane P7's goal list.

## Spec changes

(none yet)
