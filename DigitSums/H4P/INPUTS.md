# H4P outside inputs (for `SpecHL` / `BLUEPRINT.md`)

- Scope: every result from outside this repository that a proof of one of the five `H4P.SpecHL` statements needs, by the paper's own proofs (`notes/duet/inputs-h4-paper/H4-reframed-v3-r10362.tex`, "v3"; line numbers are v3).
- No `axiom` has been added anywhere. Entry 1 is the one allowed input. It is a `def … : Prop` passed as a hypothesis, not an axiom.
- Every other entry is **AWAITING MODERATOR DECISION — work on this node stopped.** The exceptions are entries marked NOT NEEDED (not on the proof path of any `SpecHL` statement).
- Node ids (L1, T1, …) refer to `BLUEPRINT.md`.
- Bibliography entries are copied verbatim (LaTeX stripped) from the `thebibliography` of v3 (lines 1242–1340).
- Citation checks: text against bibliography, and, where stated, against the arXiv record. The arXiv records were read through an automated page fetch on 17 Dec 2026; a check marked "(automated read)" is Unverified until a human opens the source.
- Mathlib: the pinned tree `v4.37.0-rc1`, rev `31ce06eaadf4`. None of entries 2–12 is in Mathlib (KNOWN: grep for the key notions, e.g. `Gowers`, Siegel–Walfisz, zero counting, found nothing usable).

---

## 1. `Inputs.DirichletGRH`: GRH for Dirichlet L-functions [Alp26] (the one allowed input)

Lean (`DigitSums/H4P/SpecHL.lean`, verbatim):
```lean
def Inputs.DirichletGRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s ≠ 0
```

Bibliography: [Alp26] L. Alpöge, announcement of a proof of the Riemann hypothesis and of the generalized Riemann hypothesis for all Dirichlet L-functions, note at alpo.ge/remark.pdf (20 November 2026), with the accompanying Lean 4 development (about 17 million lines; statements and independent kernel checks recorded at math.mit.edu/~drew/grh/) and the joint statement of the Lean FRO and the Mathlib Initiative (21 November 2026). Machine-checked; not refereed.

**Where it is used** (node L1 = `lem:grh-L2`, lines 165–243; nowhere else directly):
- **Case 1** (line 190). For each primitive `χ* mod r`, `r ∣ q`, `q ≤ Q = (log X)^B`, the contour shift to `Re s = -1/2` uses "every nontrivial zero `ρ = 1/2 + iγ` of `L(s,χ*)` lies on `Re(s) = 1/2`". The explicit formula then sums over zeros on the line only.
- **Case 2** (lines 238–242). "GRH [Alp26] for `L(s,χ)`", `χ` primitive mod `r ≤ L^B`, enters through the mean square `∫_X^{2X}|∑_{u<n≤u+y}Λ(n)χ(n) - 1_{χ=χ₀}y|² du ≪ XyL⁴` of [Sel43, SV77, Mik91].
- Through L1: `main_grh` (all three conjuncts), and the GRH branch of `DigitsRegime` in `cor_digits_single`, `cor_digits_peel`, `cor_digits_single_slot`, `cor_digits_low`. P2/P1 use L1 for the closure at `V = H`, slots `j₀, r ∈ {0,1}` (lines 539, 565–566).
- **Not used** by `reduction`, `main_grh_small_degree`, `main_grh_mid_degree`, `ur_uniform` or `prime_tuples`.

**Weakest form actually used.**
- Only primitive characters appear. Their moduli are unbounded, because `q ≤ (log X)^B` and `X → ∞`.
- The property needed is that `L(s,χ*)` has no zero with `0 < Re s < 1`, `Re s ≠ 1/2`. By the functional equation, this is the same as no zero with `1/2 < Re s < 1` (KNOWN; in Mathlib: `DirichletCharacter.completedLFunction_one_sub` for primitive `χ`).
- The Lean def quantifies over all `χ`. For imprimitive `χ` it is implied by the primitive case, because `L(s,χ) = L(s,χ*) ∏_{p∣N}(1-χ*(p)p^{-s})` and the extra factors vanish only on `Re s = 0` (KNOWN).
- So the def is equivalent to the weakest form used. Restricting it to `χ.IsPrimitive` would be an equivalent, not a strictly weaker, hypothesis. No change recommended.
- Modulus 1 (`ζ`) is included (`DirichletCharacter.LFunction_modOne_eq`). `Re s ≥ 1` is excluded already in Mathlib (`DirichletCharacter.LFunction_ne_zero_of_one_le_re`).
- To use the def in L1d, the Lean proof must still derive "nontrivial zeros of primitive `L` lie on `Re s = 1/2`". Mathlib supplies the functional-equation step; the Gamma-factor non-vanishing is needed too (unsure of the name).

**Mathlib:** not available (it is GRH). **Status:** allowed by the brief (house rule: Dirichlet GL₁ GRH via [Alp26] counts as unconditional). It is a hypothesis `hGRH : Inputs.DirichletGRH` of `main_grh` and a disjunct of `DigitsRegime`.

---

## 2. Matomäki–Radziwiłł–Tao, local minor-arc `L²` bound at `θ = 8/33` ([MRT19, Proposition 3.4])

- **As the paper uses it** (lines 87, 246, 539, 599, 603): "the unconditional local minor-arc `L²` bound of Matomäki–Radziwiłł–Tao [MRT19, Proposition 3.4] establishes `eq:all-center-L2` for all `V ≥ X^{8/33+δ}` (i.e. `θ = 8/33`)". In Lean terms: `AllCenterL2 (8/33)`.
- **Bibliography (v3):** [MRT19] K. Matomäki, M. Radziwiłł, and T. Tao, *Fourier uniformity of bounded multiplicative functions in short intervals on average*, Invent. Math. 215 (2019), 521–581 (arXiv:1707.01315).
- **Citation check: MISMATCH (automated read).**
  - arXiv:1707.01315 is K. Matomäki, M. Radziwiłł, T. Tao, *Correlations of the von Mangoldt and higher divisor functions I. Long shift ranges* (DOI 10.1112/plms.12181 on the arXiv page). It is not the "Fourier uniformity" paper.
  - Its abstract states the range `X^{8/33+ε} ≤ H ≤ X^{1-ε}`.
  - Its Proposition 3.4 ("Minor arc estimate") is for `f = Λ1_{(X,2X]}` (or `d_k`), `Q = log^B X`, `1 ≤ q ≤ Q`, `(a,q) = 1`, and has two parts:
    - (i) `∫` of `|S_f(a/q+θ)|²` over `X^{-1}log^{B'}X ≪ |θ| ≪ X^{-1/6-ε}` is `≪ X log^{-A} X`;
    - (ii) for `σ ≥ 8/33` and real `β` with `X^{-1/6-ε} ≪ |β| ≤ 1/(qQ)`, the same integral over `|θ-β| ≪ X^{-σ-ε}` is `≪ X log^{-A} X`.
  - So the cited proposition and the exponent are in the *Correlations I* paper. The title and venue in the bibliography belong to another paper. The correct venue (Proc. London Math. Soc. per the DOI prefix; volume and pages) was not verified here.
  - Unverified: that (i)+(ii) give `eq:all-center-L2` in the paper's form (every arc of length `1/V`, every `A`, minor arcs `𝔪_{b,D}` removed). This repeats SPECHL-FINDINGS F6.
- **Needed by:** node L2 → `main_grh_small_degree`, `main_grh_mid_degree`, the `d ≤ 4` branch of `DigitsRegime` (all `cor_digits_*`), and P2 at `j₀ ∈ {0,1}`, `2 ≤ d ≤ 4`.
- **Mathlib:** no.
- **Status:** AWAITING MODERATOR DECISION — work on this node stopped. The bibliography entry also needs a fix.

---

## 3. Peluse: degree-lowering, dual-difference interchange, cube-to-low-rank ([Pel20, Theorem 1.2], [Pel20, Section 4], [Pel20, Lemma 5.2])

- **As the paper uses it.** Inside `lem:w-uniform-peluse` (node L4):
  - Step 3 (line 428): "Adapting Peluse [Pel20, Theorem 1.2], Peluse–Prendiville [PP19], and Shao–Wang [SW25, Theorem 1.3], we prove by induction … `P(r_deg,k)`".
  - Line 449: "the dual-difference interchange (pure normalized Cauchy–Schwarz, zero `W`-loss; see [Pel20, Section 4])".
  - Step 4 (line 474): "we apply Peluse's cube-to-low-rank lemma [Pel20, Lemma 5.2] to the rescaled phase `Φ(h) = q'φ(u₁;h)` with tolerance `τ = C q'_W/M_t`, obtaining integer-valued `a(u₁;h)` and low-rank phases `ψ̃_i(u₁;h_î)` with `Φ(h) = a(u₁;h) + ∑_{i=1}^{s-2} ψ̃_i(u₁;h_î) + O(q'_W/M_t)`".
- **Bibliography (v3):** [Pel20] S. Peluse, *Bounds for sets with no polynomial progressions*, Forum Math. Pi 8 (2020), e16 (arXiv:1909.00309).
- **Citation check: MISMATCH (automated read of arXiv:1909.00309).**
  - The intro states only Theorem 1.1 (the `N/(log log N)^c` bound); no "Theorem 1.2" was found.
  - Lemma 5.2 there is a counting lemma: for most `s`-tuples, certain pairwise gcds are small. It is not a cube-to-low-rank lemma.
  - Degree-lowering there is Lemma 3.9.
  - The published Forum Math. Pi numbering may differ (Unverified). As cited, [Pel20, Theorem 1.2] and [Pel20, Lemma 5.2] could not be matched.
- **Not a black-box input.** The paper adapts these results; it does not apply them. Nothing published states the result needed: `W`-uniform constants `c₁, Q, η_ps, E` independent of `W` and `r`, twisted operators `e(R(m'))`, `W`-primary moduli. Taking the published statements as inputs would therefore **not** close L4. Closing it needs either an input stating `lem:w-uniform-peluse` itself (not a published result) or a full formalization (HEAVY, 25k+ lines).
- **Needed by:** L4.3b, L4.4a → L4 → `reduction`, hence every statement except `ur_uniform` and `prime_tuples`.
- **Mathlib:** no (no Gowers or box norms in Mathlib).
- **Status:** AWAITING MODERATOR DECISION — work on this node stopped.

---

## 4. Peluse–Prendiville ([PP19], no theorem number given)

- **As the paper uses it:** line 428, adapted in Step 3 of L4 (see entry 3). No statement or theorem number is given in the text.
- **Bibliography (v3):** [PP19] S. Peluse and S. Prendiville, *Quantitative bounds in the nonlinear Roth theorem*, Invent. Math. 238 (2024), 865–903 (arXiv:1903.02592).
- **Citation check:** the key says 2019 while the entry says Invent. Math. 2024, a key/year mismatch (cosmetic; the arXiv year is 2019). Title, venue and volume were not checked against the source. No theorem number is cited, so the exact input cannot be stated.
- **Needed by:** L4.3b.
- **Mathlib:** no.
- **Status:** AWAITING MODERATOR DECISION — work on this node stopped.

---

## 5. Shao–Wang ([SW25, Theorem 1.3])

- **As the paper uses it:**
  - line 428, adapted in Step 3 of L4;
  - line 603 (`rem:route-b-star`, an alternative route not used by the main proof): "invokes Shao–Wang [SW25, Theorem 1.3] at fixed `w`".
  - No statement is quoted.
- **Bibliography (v3):** [SW25] X. Shao and M. Wang, *Quantitative bounds in a popular polynomial Szemerédi theorem*, Proc. Roy. Soc. Edinburgh Sect. A (2025), doi:10.1017/prm.2025.10103 (arXiv:2505.16822).
- **Citation check:** the arXiv record matches the title and authors (automated read). The abstract describes polylogarithmic bounds for distinct-degree polynomial progressions and a popular-difference version. The theorem number 1.3 and the journal reference were not verified.
- **Needed by:** L4.3b (main route). `rem:route-b-star` is not needed.
- **Mathlib:** no.
- **Status:** AWAITING MODERATOR DECISION — work on this node stopped.

---

## 6. Conlon–Fox–Zhao Dense Model Theorem ([CFZ], no theorem number given)

- **As the paper uses it:** line 411 (Step 1 of L4). "Applying the Conlon–Fox–Zhao Dense Model Theorem [CFZ] together with the relative polynomial von Neumann theorem … including in the dual test family both the polynomial box-norm duals and the averaged localized `U²`-dual functions … yields `1`-bounded models `F̃_0,…,F̃_k` with `|Λ_{[N]}(F̃)| ≥ δ/2` and `eq:dense-u2-avg`". This is an adapted use: an enlarged dual family, and constants independent of `D` and `W`.
- **Bibliography (v3):** [CFZ15] D. Conlon, J. Fox, and Y. Zhao, *A relative Szemerédi theorem*, Geom. Funct. Anal. 25 (2015), 733–762 (arXiv:1305.5440).
- **Citation check:** the text uses key `CFZ` and the printed label is `CFZ15` (consistent). No theorem number is cited. Not checked against the source.
- **Needed by:** L4.1 → L4.
- **Mathlib:** no.
- **Status:** AWAITING MODERATOR DECISION — work on this node stopped.

---

## 7. Tao–Ziegler, relative polynomial generalized von Neumann ([TZ18, Corollary 3.9])

- **As the paper uses it:** line 411 (Step 1 of L4): "the relative polynomial von Neumann theorem along `P_0,…,P_k` (Tao–Ziegler [TZ18, Corollary 3.9])".
- **Bibliography (v3):** [TZ18] T. Tao and T. Ziegler, *Polynomial patterns in the primes*, Forum Math. Pi 6 (2018), e1 (arXiv:1603.07817).
- **Citation check: probable MISMATCH (automated read of arXiv:1603.07817).**
  - Corollary 3.9 there approximates `f` by a structured `f'` in Gowers norms ("Let `f'` be the function in Proposition 3.6 …").
  - The polynomial generalized von Neumann theorem there is Theorem 4.1 (general form Theorem 4.4).
  - [TZ18, Theorem 1.4] (cited at lines 126 and 651) is the main asymptotic theorem, which matches its use.
- **Needed by:** L4.1.
- **Mathlib:** no.
- **Status:** AWAITING MODERATOR DECISION — work on this node stopped.

---

## 8. Kravitz–Kuca–Leng, quantitative concatenation for polynomial box norms ([KKL26], [KKL26, Theorem 1.1])

- **As the paper uses it:**
  - Line 422 (Step 2 of L4, no theorem number): "Applying quantitative concatenation for polynomial box norms (Kravitz–Kuca–Leng [KKL26]) on each coset `u mod W^{k-1}` … yields … `E_u‖F̃_k(W^{k-1}·+u)‖_{U^s[(H')^k]}^{2^s} ≥ c_PET(δ,k)`".
  - Line 651 (proof of `cor:prime-tuples`): "unweighted polynomial PET induction and Kravitz–Kuca–Leng [KKL26, Theorem 1.1] (quantitative concatenation for polynomial box norms with polynomial dependence on the uniformity parameter) bound the normalized average by `≪ ‖f̃_{i₀}‖_{U^r(ℤ/(4N)ℤ)}^{c_{d,ℓ}} + N^{-c'_{d,ℓ}}` for some `r = r(d,ℓ) ≥ 2`".
- **Bibliography (v3):** [KKL26] N. Kravitz, B. Kuca, and J. Leng, *Quantitative concatenation for polynomial box norms*, Adv. Math. 489 (2026), 110820 (arXiv:2407.08636).
- **Citation check:** the arXiv record matches the title and authors (automated read). The abstract describes box-norm control of counting operators for multidimensional polynomial progressions, with polynomial losses. The theorem number 1.1 and the journal reference were not verified.
- **Needed by:** L4.2b (→ `reduction` and all that depends on it), and U5 (→ `prime_tuples`).
- **Mathlib:** no.
- **Status:** AWAITING MODERATOR DECISION — work on this node stopped.

---

## 9. Green–Tao / Goldston–Yıldırım enveloping-sieve majorant and its linear forms condition ([GT08], [GY07], no theorem numbers given)

- **As the paper uses it:** line 385 (`lem:majorant`). "`ν_{u,j}(n)` [is] the standard Green–Tao [GT08] / Goldston–Yıldırım [GY07] enveloping sieve majorant for the prime-only weight `Λ̃_j(n)` on `I_u` with sieve level `R = (H')^κ`". The lemma then asserts the `s`-dimensional linear forms condition on short intervals `I_u`, at every scale from `H'` to `N`, along `W`-primary progressions, for the `y`-shifted product majorant.
  - The proof (line 393) computes only the local factors.
  - The sieve main-term and remainder estimates are asserted ("the sieve remainder at every scale from `H'` up to `N` is `o(1)`").
  - This is an adaptation of the published linear forms estimate (short intervals, shifted pairs), not a citation of a stated theorem.
- **Bibliography (v3):**
  - [GT08] B. Green and T. Tao, *The primes contain arbitrarily long arithmetic progressions*, Ann. of Math. (2) 167 (2008), 481–547 (arXiv:math/0404188).
  - [GY07] D. A. Goldston and C. Y. Yıldırım, *Higher correlations of divisor sums related to primes. III. Small gaps between primes*, Proc. Lond. Math. Soc. (3) 95 (2007), 653–686.
- **Citation check:** the bibliography fields are consistent with the keys. No theorem numbers are cited, so the exact input cannot be stated.
- **Needed by:** L3c → L3 → `reduction` and all of `cor_digits_*`.
- **Mathlib:** no.
- **Status:** AWAITING MODERATOR DECISION — work on this node stopped.

---

## 10. Green–Tao `L³` restriction ([GT08])

- **As the paper uses it:** line 603 only (`rem:route-b-star`): "applies exact `Δ_z`-Parseval + Green–Tao `L³` restriction [GT08]".
- **Bibliography (v3):** [GT08] as in entry 9.
- **Citation check (Unverified):** no `L³` restriction theorem for the primes is known to me in [GT08]. Restriction estimates for prime majorants are usually credited to Green (Ann. of Math. 2005) and Green–Tao (2006). Possible misattribution; not checked against the sources.
- **Needed by:** nothing on the main route.
- **Status:** NOT NEEDED (`rem:route-b-star` is an alternative proof, not used for any `SpecHL` statement).

---

## 11. Selberg / Saffari–Vaughan / Mikawa: GRH mean square of primes in short intervals ([Sel43, SV77, Mik91], no theorem numbers given)

- **As the paper uses it:** lines 238–242 (Case 2 of L1). "the classical Selberg–Saffari–Vaughan–Mikawa mean-square short-interval bound [Sel43, SV77, Mik91] under GRH [Alp26] for `L(s,χ)` gives `∫_X^{2X}|∑_{u<n≤u+y}Λ(n)χ(n) - 1_{χ=χ₀}y|² du ≪ XyL⁴` (valid for `y ≫ L²`)", for primitive `χ mod r ≤ L^B`.
- **Bibliography (v3):**
  - [Sel43] A. Selberg, *On the normal density of primes in small intervals, and the difference between consecutive primes*, Arch. Math. Naturvid. 47 (1943), no. 6, 87–105.
  - [SV77] B. Saffari and R. C. Vaughan, *On the fractional parts of x/n and related sequences. II*, Ann. Inst. Fourier (Grenoble) 27 (1977), no. 2, 1–30.
  - [Mik91] H. Mikawa, *On prime twins*, Tsukuba J. Math. 15 (1991), no. 1, 19–29.
- **Citation check:** no theorem numbers are given. Selberg's 1943 result is under RH for `ζ`. That the cited works state the twisted (`χ mod r`) form with `L⁴` and uniformity in `r ≤ L^B` is Unverified.
- **Alternative:** derivable from `Inputs.DirichletGRH` via the explicit formula (HEAVY, ~3k lines, overlaps L1d/L1e). If that route is taken, no separate input is needed.
- **Needed by:** L1h → L1 → `main_grh`.
- **Mathlib:** no.
- **Status:** AWAITING MODERATOR DECISION — work on this node stopped.

---

## 12. Classical results used without a bibliography entry (finding B3 in `BLUEPRINT.md`)

These are standard textbook theorems (KNOWN). The paper cites no source or number for them, so there is no exact citation to copy. If any is to be an input, the moderator must choose the source. All are absent from Mathlib in the needed form.

- **(a) Siegel–Walfisz theorem.** `ψ(x;q,a) = x/φ(q) + O_A(x(log x)^{-A})` uniformly for `q ≤ (log x)^b`.
  - Used, as "Siegel–Walfisz gives" (line 354) and "the major-arc circle method" (line 271), in:
    - T1 (base step, 271);
    - T7d (`lem:parseval-collapse` major arcs, 354–362);
    - P2 (`j₀ ∈ {0,1}` major arcs, 539).
  - `reduction` assumes only `AllCenterL2 θ` (no GRH), so there it is an unconditional outside input. Under GRH it could be derived from `Inputs.DirichletGRH` (HEAVY).
  - Mathlib has only the fixed-modulus limit `ArithmeticFunction.vonMangoldt.tendsto_sum_modEq_div_atTop` (`NumberTheory/LSeries/WeakPNT.lean`), with no error term or uniformity.
- **(b) Selberg upper-bound sieve** for prime `(d+1)`-tuples along `x + h^j`: `T_d(X;h)/X ≪_d 𝔖_d(h)` (line 263), and the second-moment bound `C_k` (line 509).
  - Mathlib has the Λ² sieve framework (`SelbergSieve`, `siftedSum_le_sum_of_upperMoebius`). The dimension-`(d+1)` main-term evaluation is missing (HEAVY, ~3k lines, if proved).
- **(c) Explicit formula, `L'/L` bound on `Re s = -1/2`, and the Riemann–von Mangoldt local zero count `N(T₀+U,χ) - N(T₀-U,χ) ≪ U log(q(|T₀|+U+2))`** for primitive Dirichlet `L`-functions (lines 190–194, 222).
  - Mathlib has `DirichletCharacter.LFunction`, the functional equation, `mellin`/`mellinInv`. It has no zero counting and no partial-fraction formula for `L'/L` (unsure).
- **(d) Stationary-phase expansion with remainder** (line 202): textbook oscillatory-integral estimate.
- **(e) Gallagher's lemma** ("Plancherel on the short-interval lift", line 231).
- In-repo or Mathlib, so **not inputs**:
  - Dirichlet's approximation theorem (line 170; Mathlib `Real.exists_rat_abs_sub_le_and_den_le`);
  - the all-coefficient Weyl inequality (Lemma `inv`, in-repo `H4/WeylInverse.lean`, `H4/InverseBox.lean`);
  - Haight's construction [Hai73] (in-repo `H4/Haight.lean`).
- **Status of (a)–(e):** AWAITING MODERATOR DECISION — work on these nodes stopped. (b)–(e) can alternatively be proved (HEAVY). (a) can be proved only under GRH, or via Siegel's theorem (HEAVY).

---

## 13. Cited in the paper but NOT on the proof path of any `SpecHL` statement

| key | where cited | why not needed | bibliography check |
|---|---|---|---|
| [MTW26, Theorem 1.1] | 93, 126, 651 | used only for "matching the … asymptotic" in `cor:prime-tuples`, a clause `prime_tuples` omits (SPECHL-FINDINGS F15g) | entry: L. Matthiesen, J. Teräväinen, and M. Wang, *Quantitative asymptotics for polynomial patterns in the primes*, Mathematika 72 (2026), no. 3, e70103 (arXiv:2405.12190); not checked against source |
| [TZ18, Theorem 1.4] | 126, 651 | same clause | matches "Main theorem" of arXiv:1603.07817 (automated read) |
| [GTZ12], [LSS24] | 610–611 | discussion of why `thm:ur-uniform` is not routine; no proof step uses them | not checked |
| [GM24], [Hux72], [MRSTT] | 66, 93, 246, 250–251 | `rem:uncond-obstruction` commentary and introduction only | not checked |
| [Men26], [Kon19], [Rin26], [Che26], [TZ08], [MS04], [Gel68], [MR09], [MR10], [DMR11], [Spi23], [DR25] | introduction / context | comparison only | not checked |
| [GT08] `L³` restriction, [SW25] in Route B* | 603 | alternative route | see entries 5, 10 |

Status: NOT NEEDED (no moderator decision required unless the statements are widened).

---

## Summary of citation mismatches (text vs bibliography vs source)

1. **[MRT19]** (entry 2): arXiv:1707.01315 is *Correlations of the von Mangoldt and higher divisor functions I. Long shift ranges*. That paper holds Proposition 3.4 and the `8/33` range. The entry's title and venue name another MRT paper.
2. **[Pel20, Theorem 1.2]** and **[Pel20, Lemma 5.2]** (entry 3): not found as described in arXiv:1909.00309 (automated read). Theorem 1.1 is the only intro theorem; Lemma 5.2 is a gcd lemma; degree-lowering is Lemma 3.9.
3. **[TZ18, Corollary 3.9]** (entry 7): in arXiv:1603.07817 the generalized von Neumann theorem is Theorem 4.1/4.4; Corollary 3.9 is a structural approximation statement (automated read).
4. **[PP19]** (entry 4): the key's year (2019) differs from the entry's (Invent. Math. 2024). Cosmetic.
5. **[GT08] `L³` restriction** (entry 10): attribution Unverified. Not on the main route.
6. **Uncited classical inputs** (entry 12): Siegel–Walfisz, the Selberg upper sieve, the explicit formula / zero count, stationary phase, Gallagher.
