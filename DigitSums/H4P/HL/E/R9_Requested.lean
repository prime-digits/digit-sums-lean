import Mathlib

/-!
# Node R9 (Duet E seat): NEW INPUT REQUESTS (not accepted Inputs)

Two published theorems that the paper's proof of `lem:transfer-T1` (v7.3 l.343) applies verbatim,
inside the parts of Tao–Ziegler §3 that the paper adapts. They are transcribed here as `Prop`s
only; **neither is an accepted Input**, and every theorem that takes one of them as a hypothesis
is CONDITIONAL on it. No proof in this folder assumes them silently.

Source: T. Tao, T. Ziegler, *Polynomial patterns in the primes*, Forum Math. Pi 6 (2018), e1
(arXiv:1603.07817v3), file `notes/duet/inputs-h4-paper/cited-sources/TaoZiegler-1603.07817.tex`
(commit c7ce62aa), numbering as in the published version (NUMBERING.md).

## Conventions of TZ18 §1.4 (tex l.229–306), as used in the transcription
* `[A,B] = {n ∈ ℤ : A ≤ n ≤ B}` (`dI`), `[M] = {n ∈ ℕ : 1 ≤ n ≤ M}` (`nI`).
* A progression `P[−M,M] = {P·m : m ∈ [−M,M]}` is a multiset in `ℤ/Nℤ`; `Q − Q` is the difference
  multiset, so `E_{h ∈ Q−Q} Φ(h) = E_{(m,m') ∈ S×S} Φ(a(m − m'))` for `Q = a·S` (`diffAvg`).
* Dual function `𝒟^D_{Q_1..Q_D}(f)(x) = E_{h_i ∈ Q_i−Q_i} ∏_{ω ≠ 0} f(x + Σ ω_i h_i)` (`dual`).
* `E` over a finite non-empty multiset is the average (`avg`); `L²` is normalised (`L2`).
-/

open Finset

namespace H4P.HL.E.R9.Requested

/-- Average over a finset (`0` on the empty set). -/
noncomputable def avg {α : Type*} (S : Finset α) (f : α → ℝ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ x ∈ S, f x

/-- `[A, B] = {n ∈ ℤ : A ≤ n ≤ B}`. -/
noncomputable def dI (A B : ℝ) : Finset ℤ := Icc ⌈A⌉ ⌊B⌋

/-- `[M] = {n ∈ ℕ : 1 ≤ n ≤ M}`, as integers. -/
noncomputable def nI (M : ℝ) : Finset ℤ := Icc 1 ⌊M⌋

/-- `E_{h_1 ∈ Q_1−Q_1, …, h_m ∈ Q_m−Q_m} Φ(h)` for `Q_i = a_i · S_i` (multisets): average over
`(m_i, m_i') ∈ S_i × S_i` of `Φ(a_i (m_i − m_i'))`. -/
noncomputable def diffAvg {m : ℕ} (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (Φ : (Fin m → ℤ) → ℝ) : ℝ :=
  avg (Fintype.piFinset fun i => S i ×ˢ S i) fun p => Φ fun i => a i * ((p i).1 - (p i).2)

/-- `x + Σ_i ω_i h_i` in `ℤ/Nℤ`. -/
def cubePt {N m : ℕ} (x : ZMod N) (h : Fin m → ℤ) (ω : Fin m → Bool) : ZMod N :=
  x + ((∑ i, if ω i then h i else 0 : ℤ) : ZMod N)

/-- The dual function `𝒟^m_{a_1 S_1, …, a_m S_m}(f)(x)` (TZ18 tex l.287–290). -/
noncomputable def dual {N m : ℕ} (a : Fin m → ℤ) (S : Fin m → Finset ℤ) (f : ZMod N → ℝ)
    (x : ZMod N) : ℝ :=
  diffAvg a S fun h => ∏ ω ∈ (univ : Finset (Fin m → Bool)).erase (fun _ => false),
    f (cubePt x h ω)

/-- Normalised `L²(ℤ/Nℤ)` norm. -/
noncomputable def L2 {N : ℕ} [NeZero N] (f : ZMod N → ℝ) : ℝ :=
  Real.sqrt (avg univ fun x => f x ^ 2)

/-- **NEW INPUT REQUEST I1: Tao–Ziegler [TZ18, Theorem 2.6] (Dual function approximation),
tex l.528–545, transcribed.**

> Let `d, r, D ≥ 1` be natural numbers; let `d_0` be an integer with `1 ≤ d_0 ≤ d`. Suppose that
> `D_* ≥ 1` is a natural number that is sufficiently large depending on `d, r, D`. Let `ε > 0`, and
> let `K > 0` be a quantity that is sufficiently large depending on `d, r, D, D_*, ε`. Let `A` be
> sufficiently large depending on `d, r, D, D_*, ε, K`. For each `j = 1, …, D`, let
> `P_j ∈ ℤ[h_1, …, h_r]` be a polynomial of degree between `d_0 − 1` and `d − 1` inclusive with
> coefficients that are integers of magnitude at most `A`. Let `M` be sufficiently large depending
> on `d, r, D, D_*, ε, K, A`, and let `M_0, N` be such that `A^{-1} M ≤ M_0 ≤ A M` and
> `N ≥ A^{-1} M^d`. Let `f : ℤ/Nℤ → ℝ` be bounded in magnitude by `1`, and define
> `F := E_{h ∈ [M_0]^r} 𝒟^D_{P_1(h)[−M,M], …, P_D(h)[−M,M]}(f)`. Then one can find
> `F̃ : ℤ/Nℤ → [−2,2]` with `‖F − F̃‖_{L²} ≤ ε` such that `F̃ = Σ_{i=1}^k c_i F_i` with `k ≤ K`,
> `|c_i| ≤ 1`, and `F_i = ∏_{j=1}^{k_i} 𝒟^{D_*}_{q_{i,j}[A^{-2D_*} M^{d_0}]}(f_{i,j})` with
> `k_i ≤ K`, `q_{i,j} ≤ A^{D_*}` natural, and `f_{i,j} : ℤ/Nℤ → [−1,1]`.

Reading choices (to be checked by the reviewer): "sufficiently large depending on …" is
transcribed as `∃` threshold `∀` value above it, in the printed order; `M` does not depend on the
`P_j` (as printed); `N` is a natural number `≥ 1` (`ℤ/Nℤ` finite); `F_i` is printed `ℂ`-valued but
is a product of real dual functions; `𝒟^{D_*}_{q[L]}` has all `D_*` progressions equal to `q[L]`.

**Where used.** Paper v7.3 l.343 (Step 3, "the `1`-bounded input [TZ18, Theorem 2.6]") and l.355
(choice of `w`), inside the general-`K'` case of the adapted [TZ18, Proposition 3.4] (tex l.737,
l.821) for `μ_j`. Alternative to the request: prove it (it rests on [TZ18, Theorem 2.4] =
concatenation, Tao–Ziegler 2016, roughly 10⁴ Lean lines; not recommended). -/
def TZ18_Thm2_6 : Prop :=
  ∀ d r D : ℕ, 1 ≤ d → 1 ≤ r → 1 ≤ D → ∀ d₀ : ℕ, 1 ≤ d₀ → d₀ ≤ d →
  ∃ Dthr : ℕ, ∀ Dstar : ℕ, Dthr ≤ Dstar → 1 ≤ Dstar →
  ∀ ε : ℝ, 0 < ε →
  ∃ Kthr : ℝ, ∀ K : ℝ, Kthr ≤ K →
  ∃ Athr : ℝ, ∀ A : ℝ, Athr ≤ A →
  ∀ P : Fin D → MvPolynomial (Fin r) ℤ,
    (∀ j, d₀ - 1 ≤ (P j).totalDegree ∧ (P j).totalDegree ≤ d - 1) →
    (∀ j s, |((P j).coeff s : ℝ)| ≤ A) →
  ∃ Mthr : ℝ, ∀ M : ℝ, Mthr ≤ M → ∀ M₀ : ℝ, A⁻¹ * M ≤ M₀ → M₀ ≤ A * M →
  ∀ (N : ℕ) [NeZero N], A⁻¹ * M ^ d ≤ (N : ℝ) →
  ∀ f : ZMod N → ℝ, (∀ x, |f x| ≤ 1) →
    ∃ (k : ℕ) (c : Fin k → ℝ) (kk : Fin k → ℕ) (q : (i : Fin k) → Fin (kk i) → ℕ)
      (g : (i : Fin k) → Fin (kk i) → ZMod N → ℝ),
      (k : ℝ) ≤ K ∧ (∀ i, |c i| ≤ 1) ∧ (∀ i, (kk i : ℝ) ≤ K) ∧
      (∀ i j, 1 ≤ q i j ∧ (q i j : ℝ) ≤ A ^ Dstar) ∧ (∀ i j x, |g i j x| ≤ 1) ∧
      (let Ft : ZMod N → ℝ := fun x => ∑ i, c i * ∏ j, dual (m := Dstar)
          (fun _ => (q i j : ℤ)) (fun _ => nI (A ^ (-(2 * (Dstar : ℝ))) * M ^ d₀)) (g i j) x
      let F : ZMod N → ℝ := fun x =>
        avg (Fintype.piFinset fun _ : Fin r => nI M₀) fun h =>
          dual (m := D) (fun j => MvPolynomial.eval h (P j)) (fun _ => dI (-M) M) f x
      (∀ x, |Ft x| ≤ 2) ∧ L2 (fun x => F x - Ft x) ≤ ε)

/-- **NEW INPUT REQUEST I2: the dense model theorem as stated in [TZ18, Theorem 3.5]
(tex l.868–877), proved there by citation of Reingold–Trevisan–Tulsiani–Vadhan,
*Dense subsets of pseudorandom sets*, FOCS 2008, Theorem 1.1 (also [Tao–Ziegler 2008, Thm 7.1],
[Gowers, *Decompositions, approximate structure, transference…*, Thm 4.8]).**

> Let `ν : ℤ/Nℤ → ℝ⁺` with `E ν = 1 + o(1)`, and let `𝓕` be a collection of functions
> `g : ℤ/Nℤ → ℝ⁺` bounded in magnitude by `1 + o(1)`. Suppose that for any fixed `k` and any
> `g_1, …, g_k ∈ 𝓕`, `E g_1 ⋯ g_k (ν − 1) = o(1)` as `N → ∞` uniformly in the choice of
> `f_1, …, f_k`. Then for any `f : ℤ/Nℤ → ℝ` with `0 ≤ g(x) ≤ ν(x)` for all `x`, there exists
> `f' : ℤ/Nℤ → ℝ` with `0 ≤ f' ≤ 1 + o(1)` such that `E (f − f') g = o(1)` as `N → ∞` uniformly
> for all `g ∈ 𝓕`.

Reading choices: the two printed typos are read as "uniformly in `g_1, …, g_k`" and
"`0 ≤ f(x) ≤ ν(x)`"; `o(1)` as `N → ∞` is transcribed along an arbitrary sequence of moduli
`N_n → ∞` with all data indexed by `n`; the theorem uses no group structure, so `ℤ/N_nℤ` is
written `Fin (N_n)`; `ℝ⁺ = [0,∞)`.

**Where used.** Paper v7.3 l.343 (Step 3, through the adapted [TZ18, Proposition 3.6], tex l.879,
for `μ_j` and the family of dual functions). TZ apply it to signed dual functions; the reduction to
`ℝ⁺`-valued `𝓕` (via `(1 ± g)/2` and the constant `1`) is part of node R9.3, not of the Input.
Alternative to the request: prove it (RTTV's min-max/boosting proof, roughly 2000 Lean lines). -/
def TZ18_Thm3_5 : Prop :=
  ∀ (Nn : ℕ → ℕ), Filter.Tendsto Nn Filter.atTop Filter.atTop →
  ∀ (ν : (n : ℕ) → Fin (Nn n) → ℝ) (Fam : (n : ℕ) → Set (Fin (Nn n) → ℝ)),
    (∀ n x, 0 ≤ ν n x) →
    Filter.Tendsto (fun n => avg univ (ν n)) Filter.atTop (nhds 1) →
    (∃ e₀ : ℕ → ℝ, Filter.Tendsto e₀ Filter.atTop (nhds 0) ∧
      ∀ n, ∀ g ∈ Fam n, ∀ x, 0 ≤ g x ∧ g x ≤ 1 + e₀ n) →
    (∀ k : ℕ, ∃ e : ℕ → ℝ, Filter.Tendsto e Filter.atTop (nhds 0) ∧
      ∀ n, ∀ g : Fin k → Fin (Nn n) → ℝ, (∀ i, g i ∈ Fam n) →
        |avg univ fun x => (∏ i, g i x) * (ν n x - 1)| ≤ e n) →
  ∀ f : (n : ℕ) → Fin (Nn n) → ℝ, (∀ n x, 0 ≤ f n x ∧ f n x ≤ ν n x) →
    ∃ (f' : (n : ℕ) → Fin (Nn n) → ℝ) (e' : ℕ → ℝ),
      Filter.Tendsto e' Filter.atTop (nhds 0) ∧
      (∀ n x, 0 ≤ f' n x ∧ f' n x ≤ 1 + e' n) ∧
      ∀ n, ∀ g ∈ Fam n, |avg univ fun x => (f n x - f' n x) * g x| ≤ e' n

end H4P.HL.E.R9.Requested
