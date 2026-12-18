import Mathlib

/-!
# B-6: random choice of the Bézout shift; density and marginal domination

Source: `notes/duet/inputs-final-papers/v3.0/Paper1-v3.0.tex`, proof of `prop:both`, ll. 2148–2150:
"Choose `uv + wp = 1`. Average uniformly over the `g` shifts `(u + kp, w - kv)` modulo `(gp, gv)`
subject to `u` a unit mod `gp` and `w` a unit mod `gv` at every odd prime and also at two whenever
possible compatibly with this. At each prime dividing `g` at most two shifts modulo the prime are
forbidden, with one forbidden if it divides `pv`. At two always retain at least one shift by
prioritizing `u`. Thus the density is `≫ N^{-o(1)}`. Any nonunit part for `w` is confined to the
two-part of `gv`, of size `≺ 1`. For fixed `p`, averaging over retained `v` with denominator `P` and
over shifts is dominated for any nonnegative function of `u mod q₁` by `N^{o(1)}` times the uniform
average over all residues. Indeed `u mod p = v̄` gives bounded multiplicity, then the `g` shifts
cover the lifts exactly once. The symmetric assertion holds for `w` with `v` fixed."

The text gives this step in prose only. Precise statements proved here (`q₁ = gp`, `q₂ = gv`,
`P < p, v ≤ 2P`, i.e. `q₁, q₂ ∈ (Q, 2Q]` with `P = Q/g`):

* `retainedShift`, `retainedSet`: the retained shifts `k ∈ [0, g)`, `u_k = u₀ + kp`, `w_k = w₀ - kv`:
  `(u_k, gp) = 1`, and every prime `r ∣ gv` with `r ∣ w_k` is `2`, allowed only when `2 ∤ pv`
  (exactly the case where `w` cannot be kept a unit at `2` once `u` is).
* `shiftBad_count`: at each prime `r ∣ g`, at most two residues of `k mod r` are bad, at most one
  when `r = 2` (the text's count; "one forbidden if it divides `pv`" is also what the proof shows).
* `retained_density` (density): `g ≤ 3^{ω(g)} · #retainedSet`. With `three_pow_omega_le`,
  `3^{ω(g)} ≤ τ(g)²`, so the density is `≥ τ(g)^{-2}`: this is the explicit `N^{-o(1)}`.
  Proved by a sieve over the primes of `g` (`sieve_lower`, `sieve_lower_g`).
* `retained_props`: a retained shift gives a Bézout pair again, `u_k` a unit mod `gp`, and
  `(w_k, gv) = 2^e` (so it divides the `2`-part of `gv`), with `e = 0` unless `2 ∣ g`, `2 ∤ pv`.
* `marginal_domination` (general form): for parameters `t ∈ T` with bases `a_t ≡ t̄ (m)`, shift sets
  `S_t ⊆ [0, g)` of size `≥ δg`, step `|s| = m`, and at most `M` parameters per inverse class mod
  `m`: `Σ_t E_{k∈S_t} f(a_t + ks) ≤ (M/(δg)) Σ_{r mod gm} f(r)` for every `f ≥ 0`.
* `b6_marginal_u`, `b6_marginal_w` (main): the text's normalization. For fixed `p` (resp. `v`),
  `(1/P) Σ_{v} E_{k retained} f(u_k mod q₁) ≤ 2·3^{ω(g)} · E_{r mod q₁} f(r)`, and the same for
  `w_k mod q₂` averaged over `p`. The loss is `2·3^{ω(g)} ≤ 2τ(g)² ≪_η N^η` (explicit; no other loss).

Remarks on the text.
* "bounded multiplicity": for `v, v' ∈ (P, 2P]` and `p > P`, `v ≡ v' (p)` forces `v = v'`, so the
  multiplicity is `1` (`card_inv_class_le_one`). This needs `p > P`, i.e. `q₁ > Q` with `P = Q/g`,
  which holds for `q₁ ∈ (Q, 2Q]`.
* "the `g` shifts cover the lifts exactly once": only "at most once" is used (`sum_shifts_le_fiber`).
* "two-part of `gv`, of size `≺ 1`": `retained_props` confines the nonunit part to a power of `2`
  dividing `gv`. That this power is `≺ 1` is not a property of the shifts: it needs the B-1
  discard (squarefull part of the modulus `≤ N^ε`), since the `2`-part is `2` or squarefull.
  Not proved here.
* The density is per pair `(p, v)` (the retained set depends on `u₀, w₀`); averaging over the
  retained set, not over all `g` shifts, costs the factor `3^{ω(g)}` and nothing else.

Rigor: proved in Lean (standard axioms).
-/

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1.RedM

/-- Block decomposition `Σ_{k<ab} f k = Σ_{j<b} Σ_{i<a} f(aj + i)`. -/
lemma sum_range_mul_blocks {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a b : ℕ) :
    ∑ k ∈ range (a * b), f k = ∑ j ∈ range b, ∑ i ∈ range a, f (a * j + i) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- An affine map `j ↦ (c j + i) mod r` with `(c, r) = 1` permutes `range r`. -/
lemma sum_range_affine_perm {M : Type*} [AddCommMonoid M] (h : ℕ → M) (r c i : ℕ) (hr : 0 < r)
    (hc : Nat.Coprime c r) :
    ∑ j ∈ range r, h ((c * j + i) % r) = ∑ j ∈ range r, h j := by
  classical
  set φ : ℕ → ℕ := fun j => (c * j + i) % r with hφ
  have hinj : Set.InjOn φ (range r) := by
    intro j hj j' hj' hjj
    have hj1 := Finset.mem_range.1 hj
    have hj2 := Finset.mem_range.1 hj'
    have h1 : c * j + i ≡ c * j' + i [MOD r] := hjj
    have h2 : c * j ≡ c * j' [MOD r] := Nat.ModEq.add_right_cancel' i h1
    have h3 : j ≡ j' [MOD r] := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hc) h2
    exact Nat.ModEq.eq_of_lt_of_lt h3 hj1 hj2
  have hsub : (range r).image φ ⊆ range r := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_range.2 (Nat.mod_lt _ hr)
  have himg : (range r).image φ = range r :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj])
  rw [← Finset.sum_image hinj, himg]

/-- **Sieve count over a set of primes.** If for each prime `r ∈ T` the bad set of `k` depends only
on `k mod r` and at least a third of the residues mod `r` are good, then the number of `k` below
`∏_{r∈T} r` that are good at every `r ∈ T` is at least `3^{-|T|} ∏_{r∈T} r`. -/
lemma sieve_lower (Bad : ℕ → ℕ → Prop) [∀ r k, Decidable (Bad r k)] (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime) (hper : ∀ r ∈ T, ∀ k, Bad r k ↔ Bad r (k % r))
    (hcnt : ∀ r ∈ T, r ≤ 3 * ((range r).filter (fun j => ¬ Bad r j)).card) :
    (∏ r ∈ T, r) ≤ 3 ^ T.card * ((range (∏ r ∈ T, r)).filter (fun k => ∀ r ∈ T, ¬ Bad r k)).card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert r T hrT ih =>
    have hT' : ∀ r' ∈ T, r'.Prime := fun r' h => hT r' (Finset.mem_insert_of_mem h)
    have ih' := ih hT' (fun r' h => hper r' (Finset.mem_insert_of_mem h))
      (fun r' h => hcnt r' (Finset.mem_insert_of_mem h))
    have hr : r.Prime := hT r (Finset.mem_insert_self r T)
    set M' := ∏ r' ∈ T, r' with hM'
    have hcop : Nat.Coprime M' r := Nat.Coprime.prod_left fun r' hr' =>
      (Nat.coprime_primes (hT' r' hr') hr).2 (fun h => hrT (h ▸ hr'))
    have hdvd : ∀ r' ∈ T, r' ∣ M' := fun r' h => Finset.dvd_prod_of_mem _ h
    set nr := ((range r).filter (fun j => ¬ Bad r j)).card with hnr
    set cT := ((range M').filter (fun k => ∀ r' ∈ T, ¬ Bad r' k)).card with hcT
    have hcount : ((range (∏ r' ∈ insert r T, r')).filter
        (fun k => ∀ r' ∈ insert r T, ¬ Bad r' k)).card = cT * nr := by
      rw [Finset.prod_insert hrT, ← hM', mul_comm r M', Finset.card_filter,
        sum_range_mul_blocks]
      have hsplit : ∀ j i, (if ∀ r' ∈ insert r T, ¬ Bad r' (M' * j + i) then 1 else 0)
          = (if ∀ r' ∈ T, ¬ Bad r' i then 1 else 0) *
            (if ¬ Bad r ((M' * j + i) % r) then 1 else 0) := by
        intro j i
        have hmod : ∀ r' ∈ T, (M' * j + i) % r' = i % r' := by
          intro r' hr'
          simp [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd (hdvd r' hr')]
        have e : (∀ r' ∈ insert r T, ¬ Bad r' (M' * j + i)) ↔
            ((∀ r' ∈ T, ¬ Bad r' i) ∧ ¬ Bad r ((M' * j + i) % r)) := by
          rw [Finset.forall_mem_insert, hper r (Finset.mem_insert_self r T)]
          have hT2 : (∀ r' ∈ T, ¬ Bad r' (M' * j + i)) ↔ (∀ r' ∈ T, ¬ Bad r' i) := by
            constructor
            · intro h r' hr'
              have := h r' hr'
              rwa [hper r' (Finset.mem_insert_of_mem hr'), hmod r' hr',
                ← hper r' (Finset.mem_insert_of_mem hr')] at this
            · intro h r' hr'
              have := h r' hr'
              rwa [hper r' (Finset.mem_insert_of_mem hr'), ← hmod r' hr',
                ← hper r' (Finset.mem_insert_of_mem hr')] at this
          rw [hT2, and_comm]
        by_cases ha : ∀ r' ∈ T, ¬ Bad r' i <;> by_cases hb : ¬ Bad r ((M' * j + i) % r)
        · rw [if_pos (e.2 ⟨ha, hb⟩), if_pos ha, if_pos hb]
        · rw [if_neg (fun h => hb (e.1 h).2), if_pos ha, if_neg hb]
        · rw [if_neg (fun h => ha (e.1 h).1), if_neg ha, zero_mul]
        · rw [if_neg (fun h => ha (e.1 h).1), if_neg ha, zero_mul]
      simp_rw [hsplit]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      have hperm : ∀ i, ∑ j ∈ range r, (if ¬ Bad r ((M' * j + i) % r) then 1 else 0) = nr := by
        intro i
        rw [sum_range_affine_perm (fun j => if ¬ Bad r j then 1 else 0) r M' i hr.pos hcop,
          hnr, Finset.card_filter]
      simp_rw [hperm, ← Finset.sum_mul, ← Finset.card_filter]
      rfl
    rw [hcount, Finset.card_insert_of_notMem hrT, Finset.prod_insert hrT, pow_succ]
    have h2 := hcnt r (Finset.mem_insert_self r T)
    calc r * M' ≤ (3 * nr) * (3 ^ T.card * cT) := Nat.mul_le_mul h2 ih'
      _ = 3 ^ T.card * 3 * (cT * nr) := by ring


/-- The sieve count extends periodically from `rad g` to `g`:
`g ≤ 3^{ω(g)} #{k < g : k good at every prime of g}`. -/
lemma sieve_lower_g (Bad : ℕ → ℕ → Prop) [∀ r k, Decidable (Bad r k)] (g : ℕ)
    (hper : ∀ r ∈ g.primeFactors, ∀ k, Bad r k ↔ Bad r (k % r))
    (hcnt : ∀ r ∈ g.primeFactors, r ≤ 3 * ((range r).filter (fun j => ¬ Bad r j)).card) :
    g ≤ 3 ^ g.primeFactors.card *
      ((range g).filter (fun k => ∀ r ∈ g.primeFactors, ¬ Bad r k)).card := by
  classical
  set T := g.primeFactors with hT
  set rad := ∏ r ∈ T, r with hrad
  have hbase := sieve_lower Bad T (fun r hr => Nat.prime_of_mem_primeFactors hr) hper hcnt
  obtain ⟨n, hn⟩ : rad ∣ g := Nat.prod_primeFactors_dvd g
  have hdvd : ∀ r ∈ T, r ∣ rad := fun r h => Finset.dvd_prod_of_mem _ h
  have hcount : ((range g).filter (fun k => ∀ r ∈ T, ¬ Bad r k)).card
      = n * ((range rad).filter (fun k => ∀ r ∈ T, ¬ Bad r k)).card := by
    rw [Finset.card_filter, Finset.card_filter, hn, sum_range_mul_blocks]
    have : ∀ j i, (if ∀ r ∈ T, ¬ Bad r (rad * j + i) then 1 else 0)
        = (if ∀ r ∈ T, ¬ Bad r i then 1 else 0) := by
      intro j i
      have e : (∀ r ∈ T, ¬ Bad r (rad * j + i)) ↔ (∀ r ∈ T, ¬ Bad r i) := by
        refine forall₂_congr fun r hr => ?_
        rw [hper r hr, hper r hr i,
          show (rad * j + i) % r = i % r by
            simp [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd (hdvd r hr)]]
      simp only [e]
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hcount]
  calc g = rad * n := hn
    _ ≤ 3 ^ T.card * ((range rad).filter (fun k => ∀ r ∈ T, ¬ Bad r k)).card * n :=
        Nat.mul_le_mul_right n hbase
    _ = _ := by ring

/-- `3^{ω(g)} ≤ τ(g)²`, so the shift density `3^{-ω(g)}` is `≥ τ(g)^{-2} = N^{-o(1)}`. -/
lemma three_pow_omega_le (g : ℕ) (hg : 0 < g) :
    3 ^ g.primeFactors.card ≤ g.divisors.card ^ 2 := by
  classical
  have h2 : 2 ^ g.primeFactors.card ≤ g.divisors.card := by
    rw [← Finset.card_powerset]
    refine Finset.card_le_card_of_injOn (fun s => ∏ r ∈ s, r) (fun s hs => ?_) (fun s hs t ht hst => ?_)
    · have hs' := Finset.mem_powerset.1 hs
      rw [Finset.mem_coe, Nat.mem_divisors]
      exact ⟨(Finset.prod_dvd_prod_of_subset s g.primeFactors (fun r => r) hs').trans
        (Nat.prod_primeFactors_dvd g), hg.ne'⟩
    · have hs' := Finset.mem_powerset.1 (Finset.mem_coe.1 hs)
      have ht' := Finset.mem_powerset.1 (Finset.mem_coe.1 ht)
      have e1 := Nat.primeFactors_prod (s := s) (fun r hr => Nat.prime_of_mem_primeFactors (hs' hr))
      have e2 := Nat.primeFactors_prod (s := t) (fun r hr => Nat.prime_of_mem_primeFactors (ht' hr))
      simp only at hst
      rw [← e1, ← e2, hst]
  calc 3 ^ g.primeFactors.card ≤ 4 ^ g.primeFactors.card := Nat.pow_le_pow_left (by norm_num) _
    _ = (2 ^ g.primeFactors.card) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ _ := Nat.pow_le_pow_left h2 2


/-- **Retained shifts** (`prop:both`, v3.0 l. 2148). For a Bézout pair `u₀v + w₀p = 1`, the shift
`k < g` gives `(u_k, w_k) = (u₀ + kp, w₀ - kv)`. It is retained when `u_k` is a unit mod `q₁ = gp`
and `w_k` is a unit mod `q₂ = gv` at every prime, except that `2 ∣ w_k` is allowed when `2 ∤ pv`
(the only case where `2` cannot be kept for `w` once `u` is prioritized). -/
def retainedShift (g p v : ℕ) (u0 w0 : ℤ) (k : ℕ) : Prop :=
  Int.gcd (u0 + k * p) (g * p) = 1 ∧
    ∀ r ∈ (g * v).primeFactors, (r : ℤ) ∣ w0 - k * v → r = 2 ∧ ¬ 2 ∣ p * v

instance (g p v : ℕ) (u0 w0 : ℤ) : DecidablePred (retainedShift g p v u0 w0) := by
  intro k; unfold retainedShift; infer_instance

/-- The set of retained shifts `k ∈ [0, g)`. -/
def retainedSet (g p v : ℕ) (u0 w0 : ℤ) : Finset ℕ :=
  (range g).filter (retainedShift g p v u0 w0)

/-- The per-prime bad event for the shift `k` at a prime `r ∣ g`. -/
def shiftBad (p v : ℕ) (u0 w0 : ℤ) (r k : ℕ) : Prop :=
  (r : ℤ) ∣ u0 + k * p ∨ ((r : ℤ) ∣ w0 - k * v ∧ ¬ (r = 2 ∧ ¬ 2 ∣ p * v))

instance (p v : ℕ) (u0 w0 : ℤ) (r k : ℕ) : Decidable (shiftBad p v u0 w0 r k) := by
  unfold shiftBad; infer_instance

lemma dvd_affine_mod (r : ℕ) (a s : ℤ) (k : ℕ) :
    (r : ℤ) ∣ a + k * s ↔ (r : ℤ) ∣ a + ((k % r : ℕ) : ℤ) * s := by
  have hk : ((k : ℕ) : ℤ) = ((k % r : ℕ) : ℤ) + r * ((k / r : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mod_add_div k r).symm
  rw [hk, show a + ((k % r : ℕ) + r * (k / r : ℕ) : ℤ) * s
      = (a + ((k % r : ℕ) : ℤ) * s) + r * ((k / r : ℕ) * s) by ring]
  exact (dvd_add_left (dvd_mul_right _ _))

/-- An affine congruence `r ∣ a + js` (`r` prime, not `r ∣ a ∧ r ∣ s`) has at most one solution
`j < r`. -/
lemma card_affine_sol_le_one (r : ℕ) (hr : r.Prime) (a s : ℤ) (h : ¬ ((r : ℤ) ∣ a ∧ (r : ℤ) ∣ s)) :
    ((range r).filter (fun j : ℕ => (r : ℤ) ∣ a + (j : ℤ) * s)).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro j hj j' hj'
  obtain ⟨hj1, h1⟩ := Finset.mem_filter.1 hj
  obtain ⟨hj2, h2⟩ := Finset.mem_filter.1 hj'
  have hrp : Prime (r : ℤ) := Nat.prime_iff_prime_int.1 hr
  have hdiff : (r : ℤ) ∣ (j - j' : ℤ) * s := by
    have := dvd_sub h1 h2; rw [show a + j * s - (a + j' * s) = (j - j' : ℤ) * s by ring] at this
    exact this
  rcases hrp.dvd_or_dvd hdiff with hd | hd
  · have hlt1 := Finset.mem_range.1 hj1
    have hlt2 := Finset.mem_range.1 hj2
    have : (j : ℤ) ≡ j' [ZMOD r] := (Int.modEq_iff_dvd.2 hd).symm
    have h3 : j ≡ j' [MOD r] := Int.natCast_modEq_iff.1 this
    exact Nat.ModEq.eq_of_lt_of_lt h3 hlt1 hlt2
  · exfalso; apply h; refine ⟨?_, hd⟩
    have : (r : ℤ) ∣ a + j * s - j * s := dvd_sub h1 (dvd_mul_of_dvd_right hd _)
    simpa using this

/-- If `r ∣ s` and `r ∤ a`, `r ∣ a + js` has no solution. -/
lemma card_affine_sol_zero (r : ℕ) (a s : ℤ) (hs : (r : ℤ) ∣ s) (ha : ¬ (r : ℤ) ∣ a) :
    ((range r).filter (fun j : ℕ => (r : ℤ) ∣ a + (j : ℤ) * s)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ h
  apply ha
  have : (r : ℤ) ∣ a + j * s - j * s := dvd_sub h (dvd_mul_of_dvd_right hs _)
  simpa using this


lemma shiftBad_mod (p v : ℕ) (u0 w0 : ℤ) (r k : ℕ) :
    shiftBad p v u0 w0 r k ↔ shiftBad p v u0 w0 r (k % r) := by
  unfold shiftBad
  rw [dvd_affine_mod r u0 p k,
    show w0 - (k : ℤ) * v = w0 + (k : ℤ) * (-(v : ℤ)) by ring, dvd_affine_mod r w0 (-(v : ℤ)) k,
    show w0 - ((k % r : ℕ) : ℤ) * v = w0 + ((k % r : ℕ) : ℤ) * (-(v : ℤ)) by ring]

lemma not_dvd_pair_of_bezout (r : ℕ) (hr : r.Prime) (a b s t : ℤ) (h : a * s + b * t = 1) :
    ¬ ((r : ℤ) ∣ a ∧ (r : ℤ) ∣ t) := by
  rintro ⟨h1, h2⟩
  have : (r : ℤ) ∣ 1 := h ▸ dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
  have h1' : (r : ℤ) ∣ (1 : ℕ) := by exact_mod_cast this
  exact hr.one_lt.ne' (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 h1'))

/-- At each prime `r` at most two residues of `k` are bad, and at most one if `r = 2`; hence at
least a third of the residues are good. -/
lemma shiftBad_count (p v : ℕ) (u0 w0 : ℤ) (huw : u0 * v + w0 * p = 1) (r : ℕ) (hr : r.Prime) :
    r ≤ 3 * ((range r).filter (fun j => ¬ shiftBad p v u0 w0 r j)).card := by
  classical
  have hU : ¬ ((r : ℤ) ∣ u0 ∧ (r : ℤ) ∣ (p : ℤ)) := not_dvd_pair_of_bezout r hr u0 w0 v p huw
  have hW : ¬ ((r : ℤ) ∣ w0 ∧ (r : ℤ) ∣ (-(v : ℤ))) := by
    rintro ⟨h1, h2⟩
    exact not_dvd_pair_of_bezout r hr w0 u0 p v (by linarith) ⟨h1, (dvd_neg).1 h2⟩
  set A := (range r).filter (fun j : ℕ => (r : ℤ) ∣ u0 + (j : ℤ) * p) with hA
  set Bw := (range r).filter (fun j : ℕ => (r : ℤ) ∣ w0 + (j : ℤ) * (-(v : ℤ))) with hBw
  have hA1 : A.card ≤ 1 := card_affine_sol_le_one r hr u0 p hU
  have hB1 : Bw.card ≤ 1 := card_affine_sol_le_one r hr w0 (-(v : ℤ)) hW
  have hsub : ∀ E : Prop, [Decidable E] → (E ↔ (r = 2 ∧ ¬ 2 ∣ p * v)) →
      (range r).filter (fun j => shiftBad p v u0 w0 r j) ⊆ A ∪ (if E then ∅ else Bw) := by
    intro E _ hE j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
    rcases hj2 with h | ⟨h, hne⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hj1, h⟩)
    · refine Finset.mem_union_right _ ?_
      rw [if_neg (fun h' => hne (hE.1 h'))]
      exact Finset.mem_filter.2 ⟨hj1, by rw [show w0 + (j : ℤ) * (-(v : ℤ)) = w0 - j * v by ring]; exact h⟩
  have hbad : ((range r).filter (fun j => shiftBad p v u0 w0 r j)).card ≤ if r = 2 then 1 else 2 := by
    have hs := hsub (r = 2 ∧ ¬ 2 ∣ p * v) Iff.rfl
    refine (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans ?_)
    by_cases h2 : r = 2
    · rw [if_pos h2]
      by_cases hpv : 2 ∣ p * v
      · rw [if_neg (fun h => h.2 hpv)]
        rw [h2] at hU hW
        rcases (Nat.Prime.dvd_mul Nat.prime_two).1 hpv with hp2 | hv2
        · have : ((range 2).filter (fun j : ℕ => ((2 : ℕ) : ℤ) ∣ u0 + (j : ℤ) * p)).card = 0 :=
            card_affine_sol_zero 2 u0 p (by exact_mod_cast hp2)
              (fun h => hU ⟨h, by exact_mod_cast hp2⟩)
          rw [hA, h2, this]; omega
        · have : ((range 2).filter (fun j : ℕ => ((2 : ℕ) : ℤ) ∣ w0 + (j : ℤ) * (-(v : ℤ)))).card
              = 0 := card_affine_sol_zero 2 w0 (-(v : ℤ))
              ((dvd_neg).2 (by exact_mod_cast hv2)) (fun h => hW ⟨h, (dvd_neg).2 (by exact_mod_cast hv2)⟩)
          rw [hBw, h2, this]; omega
      · rw [if_pos ⟨h2, hpv⟩, Finset.card_empty, add_zero]; exact hA1
    · rw [if_neg h2]
      split_ifs
      · rw [Finset.card_empty]; omega
      · omega
  have htot := Finset.card_filter_add_card_filter_not
    (s := range r) (fun j => shiftBad p v u0 w0 r j)
  rw [Finset.card_range] at htot
  have h2 := hr.two_le
  split_ifs at hbad with hr2 <;> omega


/-- A shift that is good at every prime of `g` is retained. -/
lemma retained_of_good (g p v : ℕ) (hg : 0 < g) (u0 w0 : ℤ) (huw : u0 * v + w0 * p = 1) (k : ℕ)
    (hk : ∀ r ∈ g.primeFactors, ¬ shiftBad p v u0 w0 r k) : retainedShift g p v u0 w0 k := by
  refine ⟨?_, ?_⟩
  · show Nat.gcd (u0 + k * p).natAbs ((g : ℤ) * p).natAbs = 1
    apply Nat.coprime_of_dvd
    intro t ht h1 h2
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h2
    have h1' : (t : ℤ) ∣ u0 + k * p := Int.natCast_dvd.2 h1
    rcases (Nat.Prime.dvd_mul ht).1 h2 with htg | htp
    · exact (hk t (Nat.mem_primeFactors.2 ⟨ht, htg, hg.ne'⟩)) (Or.inl h1')
    · have htp' : (t : ℤ) ∣ p := Int.natCast_dvd_natCast.2 htp
      have : (t : ℤ) ∣ u0 := by
        have := dvd_sub h1' (dvd_mul_of_dvd_right htp' (k : ℤ)); simpa using this
      exact not_dvd_pair_of_bezout t ht u0 w0 v p huw ⟨this, htp'⟩
  · intro r hr hdiv
    obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.1 hr
    rcases (Nat.Prime.dvd_mul hrp).1 hrd with hrg | hrv
    · by_contra hne
      exact hk r (Nat.mem_primeFactors.2 ⟨hrp, hrg, hg.ne'⟩) (Or.inr ⟨hdiv, hne⟩)
    · exfalso
      have hrv' : (r : ℤ) ∣ v := Int.natCast_dvd_natCast.2 hrv
      have : (r : ℤ) ∣ w0 := by
        have := dvd_add hdiv (dvd_mul_of_dvd_right hrv' (k : ℤ)); simpa using this
      exact not_dvd_pair_of_bezout r hrp w0 u0 p v (by linarith) ⟨this, hrv'⟩

/-- **Density of retained shifts** (`prop:both`, v3.0 ll. 2148–2149): at least `g / 3^{ω(g)}` of
the `g` shifts are retained. Combined with `three_pow_omega_le`, the density is `≥ τ(g)^{-2}`. -/
theorem retained_density (g p v : ℕ) (hg : 0 < g) (u0 w0 : ℤ) (huw : u0 * v + w0 * p = 1) :
    g ≤ 3 ^ g.primeFactors.card * (retainedSet g p v u0 w0).card := by
  classical
  refine (sieve_lower_g (shiftBad p v u0 w0) g (fun r _ k => shiftBad_mod p v u0 w0 r k)
    (fun r hr => shiftBad_count p v u0 w0 huw r (Nat.prime_of_mem_primeFactors hr))).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro k hk
  obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
  exact Finset.mem_filter.2 ⟨hk1, retained_of_good g p v hg u0 w0 huw k hk2⟩

/-- **What a retained shift gives** (`prop:both`, v3.0 l. 2148): `(u_k, w_k)` is again a Bézout
pair, `u_k` is a unit mod `gp`, the nonunit part of `w_k` mod `gv` is a power of `2` (so it divides
the `2`-part of `gv`), and it is trivial unless `2 ∣ g`, `2 ∤ pv`. -/
theorem retained_props (g p v : ℕ) (hg : 0 < g) (hv : 0 < v) (u0 w0 : ℤ) (k : ℕ)
    (hk : k ∈ retainedSet g p v u0 w0) :
    k < g ∧ (u0 + k * p) * v + (w0 - k * v) * p = u0 * v + w0 * p ∧
      Int.gcd (u0 + k * p) (g * p) = 1 ∧
      (∃ e : ℕ, Int.gcd (w0 - k * v) (g * v) = 2 ^ e) ∧
      ((2 ∣ p * v ∨ ¬ 2 ∣ g) → Int.gcd (w0 - k * v) (g * v) = 1) := by
  obtain ⟨hk1, hu, hw⟩ := Finset.mem_filter.1 hk
  have hgv : 0 < g * v := Nat.mul_pos hg hv
  have hprime : ∀ r : ℕ, r.Prime → r ∣ Int.gcd (w0 - k * v) (g * v) → r = 2 ∧ ¬ 2 ∣ p * v := by
    intro r hr hd
    have h1 : r ∣ (w0 - k * v).natAbs := hd.trans (Nat.gcd_dvd_left _ _)
    have h2 : r ∣ ((g : ℤ) * v).natAbs := hd.trans (Nat.gcd_dvd_right _ _)
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h2
    exact hw r (Nat.mem_primeFactors.2 ⟨hr, h2, hgv.ne'⟩) (Int.natCast_dvd.2 h1)
  have hne : Int.gcd (w0 - k * v) (g * v) ≠ 0 := by
    intro h0
    rw [Int.gcd_eq_zero_iff] at h0
    have : ((g : ℤ) * v) ≠ 0 := by positivity
    exact this h0.2
  refine ⟨Finset.mem_range.1 hk1, by ring, hu,
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hne (fun hr hd => (hprime _ hr hd).1)⟩, ?_⟩
  intro hcase
  rw [Nat.eq_one_iff_not_exists_prime_dvd]
  intro r hr hd
  obtain ⟨hr2, hpv⟩ := hprime r hr hd
  subst hr2
  rcases hcase with h | h
  · exact hpv h
  · have h2 : 2 ∣ ((g : ℤ) * v).natAbs := hd.trans (Nat.gcd_dvd_right _ _)
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h2
    rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h2 with h' | h'
    · exact h h'
    · exact hpv (dvd_mul_of_dvd_right h' p)


/-- **The `g` shifts cover the lifts at most once**: for `|s| = m`, the residues `a + ks mod gm`,
`k < g`, are distinct and all `≡ a (m)`. Hence for `f ≥ 0` the sum over shifts is at most the sum
of `f` over the residue class `a mod m` in `ZMod (gm)` (with equality, as the text notes, but
only the inequality is needed). -/
lemma sum_shifts_le_fiber (g m q : ℕ) [NeZero q] (hq : q = g * m) (hm : 0 < m) (a s : ℤ)
    (hs : s.natAbs = m) (f : ZMod q → ℝ) (hf : ∀ r, 0 ≤ f r) :
    ∑ k ∈ range g, f ((a + k * s : ℤ) : ZMod q)
      ≤ ∑ r : ZMod q, if ZMod.castHom (hq ▸ dvd_mul_left m g : m ∣ q) (ZMod m) r = (a : ZMod m)
          then f r else 0 := by
  classical
  set φ : ℕ → ZMod q := fun k => ((a + k * s : ℤ) : ZMod q) with hφ
  have hinj : Set.InjOn φ (range g) := by
    intro k hk k' hk' h
    have hk1 := Finset.mem_range.1 hk
    have hk2 := Finset.mem_range.1 hk'
    have h1 : (a + k * s : ℤ) ≡ a + k' * s [ZMOD q] := (ZMod.intCast_eq_intCast_iff _ _ _).1 h
    have h2 : (q : ℤ) ∣ ((k' : ℤ) - k) * s := by
      have := Int.modEq_iff_dvd.1 h1
      rw [show a + (k' : ℤ) * s - (a + k * s) = ((k' : ℤ) - k) * s by ring] at this
      exact this
    have h3 : q ∣ (((k' : ℤ) - k).natAbs) * m := by
      rw [← hs, ← Int.natAbs_mul]; exact Int.natCast_dvd.1 h2
    rw [hq] at h3
    have h4 : g ∣ ((k' : ℤ) - k).natAbs := Nat.dvd_of_mul_dvd_mul_right hm h3
    have h5 : ((k' : ℤ) - k).natAbs < g := by omega
    have h6 := Nat.eq_zero_of_dvd_of_lt h4 h5
    omega
  have hsdvd : (m : ℤ) ∣ s := Int.natCast_dvd.2 (by rw [hs])
  have himg : ∀ k ∈ range g, ZMod.castHom (hq ▸ dvd_mul_left m g : m ∣ q) (ZMod m) (φ k)
      = (a : ZMod m) := by
    intro k _
    simp only [hφ, map_intCast]
    push_cast
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd s m).2 hsdvd, mul_zero, add_zero]
  rw [← Finset.sum_filter, ← Finset.sum_image hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => hf r)
  intro r hr
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hr
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, himg k hk⟩

/-- **Marginal domination** (`prop:both`, v3.0 ll. 2149–2150), general form. A family of
parameters `t ∈ T` (the varying denominator), each with a base `a_t ≡ t̄ (m)` and a set `S_t` of at
least `δ g` shifts among the `g` shifts `a_t + ks`, `|s| = m`; `M` bounds the number of `t ∈ T` in
one inverse class mod `m`. Then for every `f ≥ 0` on `ZMod (gm)`,
`Σ_t E_{k∈S_t} f(a_t + ks) ≤ (M/(δ g)) Σ_{r mod gm} f(r)`. No independence between the two sides
is used. -/
theorem marginal_domination (g m q : ℕ) [NeZero q] (hq : q = g * m) (hg : 0 < g) (hm : 0 < m)
    (s : ℤ) (hs : s.natAbs = m) (T : Finset ℕ) (a : ℕ → ℤ) (ha : ∀ t ∈ T, a t * t ≡ 1 [ZMOD m])
    (S : ℕ → Finset ℕ) (hS : ∀ t ∈ T, S t ⊆ range g) (δ : ℝ) (hδ : 0 < δ)
    (hSc : ∀ t ∈ T, δ * g ≤ (S t).card) (M : ℕ)
    (hM : ∀ x : ZMod m, (T.filter (fun t : ℕ => ((t : ℕ) : ZMod m) * x = 1)).card ≤ M)
    (f : ZMod q → ℝ) (hf : ∀ r, 0 ≤ f r) :
    ∑ t ∈ T, (1 / ((S t).card : ℝ)) * ∑ k ∈ S t, f ((a t + k * s : ℤ) : ZMod q)
      ≤ M / (δ * g) * ∑ r, f r := by
  classical
  have hdv : m ∣ q := hq ▸ dvd_mul_left m g
  set π := ZMod.castHom (hq ▸ dvd_mul_left m g : m ∣ q) (ZMod m) with hπ
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  have hδg : 0 < δ * g := mul_pos hδ hgr
  -- step 1 and 2: each average is at most `(1/(δ g)) Σ_{r ≡ a_t} f r`
  have hstep : ∀ t ∈ T, (1 / ((S t).card : ℝ)) * ∑ k ∈ S t, f ((a t + k * s : ℤ) : ZMod q)
      ≤ 1 / (δ * g) * ∑ r : ZMod q, if π r = (a t : ZMod m) then f r else 0 := by
    intro t ht
    have hcard : 0 < ((S t).card : ℝ) := lt_of_lt_of_le hδg (hSc t ht)
    have h1 : ∑ k ∈ S t, f ((a t + k * s : ℤ) : ZMod q)
        ≤ ∑ k ∈ range g, f ((a t + k * s : ℤ) : ZMod q) :=
      Finset.sum_le_sum_of_subset_of_nonneg (hS t ht) (fun _ _ _ => hf _)
    have h2 := sum_shifts_le_fiber g m q hq hm (a t) s hs f hf
    have h0 : 0 ≤ ∑ k ∈ S t, f ((a t + k * s : ℤ) : ZMod q) := Finset.sum_nonneg fun _ _ => hf _
    calc (1 / ((S t).card : ℝ)) * ∑ k ∈ S t, f ((a t + k * s : ℤ) : ZMod q)
        ≤ 1 / (δ * g) * ∑ k ∈ S t, f ((a t + k * s : ℤ) : ZMod q) := by
          gcongr; exact hSc t ht
      _ ≤ 1 / (δ * g) * ∑ r : ZMod q, if π r = (a t : ZMod m) then f r else 0 := by
          gcongr; exact h1.trans h2
  -- step 3: exchange and count the `t` in one class
  have hcount : ∀ r : ZMod q, (T.filter (fun t => π r = (a t : ZMod m))).card ≤ M := by
    intro r
    refine le_trans (Finset.card_le_card ?_) (hM (π r))
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 ht
    refine Finset.mem_filter.2 ⟨ht1, ?_⟩
    have := (ZMod.intCast_eq_intCast_iff _ _ _).2 (ha t ht1)
    push_cast at this
    rw [ht2, mul_comm]; exact this
  calc ∑ t ∈ T, (1 / ((S t).card : ℝ)) * ∑ k ∈ S t, f ((a t + k * s : ℤ) : ZMod q)
      ≤ ∑ t ∈ T, 1 / (δ * g) * ∑ r : ZMod q, if π r = (a t : ZMod m) then f r else 0 :=
        Finset.sum_le_sum hstep
    _ = 1 / (δ * g) * ∑ r : ZMod q, f r * (T.filter (fun t => π r = (a t : ZMod m))).card := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ 1 / (δ * g) * ∑ r : ZMod q, f r * M := by
        gcongr with r
        · exact hf r
        · exact_mod_cast hcount r
    _ = M / (δ * g) * ∑ r, f r := by
        rw [← Finset.sum_mul]; ring


/-- Denominators in `(P, 2P]` lie in distinct classes mod `m > P`: each inverse class mod `m`
contains at most one of them ("`u mod p = v̄` gives bounded multiplicity"). -/
lemma card_inv_class_le_one (m : ℕ) (P : ℝ) (hPm : P < m) (T : Finset ℕ)
    (hT : ∀ t ∈ T, P < t ∧ (t : ℝ) ≤ 2 * P) (x : ZMod m) :
    (T.filter (fun t : ℕ => ((t : ℕ) : ZMod m) * x = 1)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, h⟩ := Finset.mem_filter.1 ht
  obtain ⟨ht2, h'⟩ := Finset.mem_filter.1 ht'
  have e : ((t : ℕ) : ZMod m) = ((t' : ℕ) : ZMod m) := by
    linear_combination (-(t : ZMod m)) * h' + (t' : ZMod m) * h
  have e2 : ((t : ℤ) : ZMod m) = ((t' : ℤ) : ZMod m) := by exact_mod_cast e
  have hd : (m : ℤ) ∣ (t' : ℤ) - t := Int.modEq_iff_dvd.1 ((ZMod.intCast_eq_intCast_iff _ _ _).1 e2)
  have hb1 := hT t ht1
  have hb2 := hT t' ht2
  have habs : |((t' : ℤ) - t)| < m := by
    have : |((t' : ℝ) - t)| < m := by rw [abs_lt]; constructor <;> linarith
    exact_mod_cast this
  have := Int.eq_zero_of_abs_lt_dvd hd habs
  omega

/-- **B-6, `u`-side** (`prop:both`, v3.0 ll. 2148–2150). Fix `g`, `p` with `P < p ≤ 2P`
(`q₁ = gp`). For each denominator `v ∈ V ⊆ (P, 2P]` with a Bézout pair `u₀(v)v + w₀(v)p = 1`, average
uniformly over the retained shifts `k`, `u_k = u₀(v) + kp`. Then for every `f ≥ 0` on residues
mod `q₁`, the average over `v` with denominator `P` and over retained shifts is at most
`2·3^{ω(g)} ≤ 2τ(g)²` times the uniform average of `f` over all residues mod `q₁`. -/
theorem b6_marginal_u (g p q1 : ℕ) [NeZero q1] (hq1 : q1 = g * p) (hg : 0 < g) (hp : 0 < p)
    (P : ℝ) (hP : 0 < P) (hPp : P < p) (hp2 : (p : ℝ) ≤ 2 * P) (V : Finset ℕ)
    (hV : ∀ v ∈ V, P < v ∧ (v : ℝ) ≤ 2 * P) (u0 w0 : ℕ → ℤ)
    (huw : ∀ v ∈ V, u0 v * v + w0 v * p = 1) (f : ZMod q1 → ℝ) (hf : ∀ r, 0 ≤ f r) :
    (1 / P) * ∑ v ∈ V, (1 / ((retainedSet g p v (u0 v) (w0 v)).card : ℝ)) *
        ∑ k ∈ retainedSet g p v (u0 v) (w0 v), f ((u0 v + k * p : ℤ) : ZMod q1)
      ≤ 2 * 3 ^ g.primeFactors.card * ((1 / (q1 : ℝ)) * ∑ r, f r) := by
  set ω := g.primeFactors.card
  have h3 : (0 : ℝ) < 3 ^ ω := by positivity
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hmd := marginal_domination g p q1 hq1 hg hp (p : ℤ) (Int.natAbs_natCast p) V u0
    (fun v hv => Int.modEq_iff_dvd.2 ⟨w0 v, by linear_combination -(huw v hv)⟩)
    (fun v => retainedSet g p v (u0 v) (w0 v)) (fun v _ => Finset.filter_subset _ _)
    (1 / 3 ^ ω) (by positivity)
    (fun v hv => by
      have := retained_density g p v hg (u0 v) (w0 v) (huw v hv)
      have h' : (g : ℝ) ≤ 3 ^ ω * ((retainedSet g p v (u0 v) (w0 v)).card : ℝ) := by
        exact_mod_cast this
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h3]; linarith)
    1 (card_inv_class_le_one p P hPp V hV) f hf
  have hS : 0 ≤ ∑ r, f r := Finset.sum_nonneg fun r _ => hf r
  have hq1r : (q1 : ℝ) = g * p := by rw [hq1]; push_cast; ring
  calc (1 / P) * ∑ v ∈ V, (1 / ((retainedSet g p v (u0 v) (w0 v)).card : ℝ)) *
        ∑ k ∈ retainedSet g p v (u0 v) (w0 v), f ((u0 v + k * p : ℤ) : ZMod q1)
      ≤ (1 / P) * ((1 : ℕ) / (1 / 3 ^ ω * g) * ∑ r, f r) := by gcongr
    _ = 3 ^ ω / (g * P) * ∑ r, f r := by push_cast; field_simp
    _ ≤ 3 ^ ω / (g * (p / 2)) * ∑ r, f r := by
        gcongr
        linarith
    _ = 2 * 3 ^ ω * ((1 / (q1 : ℝ)) * ∑ r, f r) := by rw [hq1r]; field_simp

/-- **B-6, `w`-side** (`prop:both`, v3.0 l. 2150, "the symmetric assertion holds for `w` with `v`
fixed"). Fix `g`, `v` with `P < v ≤ 2P` (`q₂ = gv`); average over `p ∈ Ps ⊆ (P, 2P]` with Bézout
pairs `u₀(p)v + w₀(p)p = 1` and over the retained shifts, `w_k = w₀(p) - kv`. -/
theorem b6_marginal_w (g v q2 : ℕ) [NeZero q2] (hq2 : q2 = g * v) (hg : 0 < g) (hv : 0 < v)
    (P : ℝ) (hP : 0 < P) (hPv : P < v) (hv2 : (v : ℝ) ≤ 2 * P) (Ps : Finset ℕ)
    (hPs : ∀ p ∈ Ps, P < p ∧ (p : ℝ) ≤ 2 * P) (u0 w0 : ℕ → ℤ)
    (huw : ∀ p ∈ Ps, u0 p * v + w0 p * p = 1) (f : ZMod q2 → ℝ) (hf : ∀ r, 0 ≤ f r) :
    (1 / P) * ∑ p ∈ Ps, (1 / ((retainedSet g p v (u0 p) (w0 p)).card : ℝ)) *
        ∑ k ∈ retainedSet g p v (u0 p) (w0 p), f ((w0 p - k * v : ℤ) : ZMod q2)
      ≤ 2 * 3 ^ g.primeFactors.card * ((1 / (q2 : ℝ)) * ∑ r, f r) := by
  set ω := g.primeFactors.card
  have h3 : (0 : ℝ) < 3 ^ ω := by positivity
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  have hmd := marginal_domination g v q2 hq2 hg hv (-(v : ℤ)) (by simp) Ps w0
    (fun p hp => Int.modEq_iff_dvd.2 ⟨u0 p, by linear_combination -(huw p hp)⟩)
    (fun p => retainedSet g p v (u0 p) (w0 p)) (fun p _ => Finset.filter_subset _ _)
    (1 / 3 ^ ω) (by positivity)
    (fun p hp => by
      have := retained_density g p v hg (u0 p) (w0 p) (huw p hp)
      have h' : (g : ℝ) ≤ 3 ^ ω * ((retainedSet g p v (u0 p) (w0 p)).card : ℝ) := by
        exact_mod_cast this
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h3]; linarith)
    1 (card_inv_class_le_one v P hPv Ps hPs) f hf
  have hS : 0 ≤ ∑ r, f r := Finset.sum_nonneg fun r _ => hf r
  have hq2r : (q2 : ℝ) = g * v := by rw [hq2]; push_cast; ring
  have hrw : ∀ p k : ℕ, ((w0 p - k * v : ℤ) : ZMod q2) = ((w0 p + k * (-(v : ℤ)) : ℤ) : ZMod q2) := by
    intro p k; congr 1; ring
  simp_rw [hrw]
  calc (1 / P) * ∑ p ∈ Ps, (1 / ((retainedSet g p v (u0 p) (w0 p)).card : ℝ)) *
        ∑ k ∈ retainedSet g p v (u0 p) (w0 p), f ((w0 p + k * (-(v : ℤ)) : ℤ) : ZMod q2)
      ≤ (1 / P) * ((1 : ℕ) / (1 / 3 ^ ω * g) * ∑ r, f r) := by gcongr
    _ = 3 ^ ω / (g * P) * ∑ r, f r := by push_cast; field_simp
    _ ≤ 3 ^ ω / (g * (v / 2)) * ∑ r, f r := by
        gcongr
        linarith
    _ = 2 * 3 ^ ω * ((1 / (q2 : ℝ)) * ∑ r, f r) := by rw [hq2r]; field_simp

end DigitSums.H1.RedM

#print axioms DigitSums.H1.RedM.retained_density
#print axioms DigitSums.H1.RedM.retained_props
#print axioms DigitSums.H1.RedM.three_pow_omega_le
#print axioms DigitSums.H1.RedM.marginal_domination
#print axioms DigitSums.H1.RedM.b6_marginal_u
#print axioms DigitSums.H1.RedM.b6_marginal_w
