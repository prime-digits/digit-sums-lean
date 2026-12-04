import DigitSums.LemmaA2

/-!
# Paper III, Lemma A′: decay near `α = 1/2` for `n` without long runs

Paper: `papers/paper-III-every-n/prime_plus_integer_every_n.tex`, Section `sec:J`, Lemma A′.

With `f(u) = e(α [s(u) - s((n - u) mod 2^Q)])` (`fA`), `0 ≤ n < 2^Q` without `R + 1` consecutive
equal binary digits among the positions `0, …, Q - 1` (`NoRun`; for `n` with exactly `Q` digits
this is the paper's "no run longer than `R`"), `R ≥ 1` and `‖α - 1/2‖ ≤ 0.04`: for all `κ`, `λ`
and real `t`, `|Σ_{u < 2^λ} f(u 2^κ) e(-u t)| ≤ 2^λ (159/160)^{⌊λ/(R+5)⌋ - 2}` (`lemmaAprime`;
natural subtraction in the exponent; the paper states it for `λ ≥ 1` and `n` with exactly `Q`
digits).

The proof is the paper's. Stage 1, "Two steps" (`twostep`): along the chain of carries with
`m = ⌊n/2^κ⌋ mod 2^λ`, the exact amplitudes `A_j(c)` (`Ssum`, with the exact real `2^j t`) satisfy
the two-step rules; from a free position the two paths to carry `1 - b` combine to
`|1 + 2 C_{j+1}|` (`norm_free`). Stage 2, "Bounding matrices" (`Kstep`, `traj`): the normalized
masses at even positions are dominated by a nonnegative linear recursion whose columns sum to at
most `1` (`tot_Kstep`); "Free mass" (`free_two`, `two_pairs`): over two pairs, one good, a free
mass loses `1/80`; "Stuck mass" (`stuck_block`): before the first boundary stuck mass stays stuck,
then is split or freed and loses `1/160`; so a block of `B = ⌊(R - 1)/2⌋ + 3` pairs with a
boundary has column sums at most `159/160` (`block_le`, `blocks_le`, `dominate`). Stage 5, "Good
pairs" (`good_pair_trig`, `acoef_good`): of two consecutive pairs one has `C_{2i+1} ≤ 0.9`, from
`cos(0.15π) ≤ 0.9` and `cos(0.16π) ≤ 0.9` (Mathlib's `Real.cos_bound`). Stage 6 (`boundary_block`):
every block inside the digits has a first boundary. Stage 7: counting (`exp_count`) and the case
`λ > Q'`, where of two consecutive factors `|cos π(α - 2^{j+Q'} t)|` one is at most
`cos(π‖α‖/3) ≤ 159/160` (the paper's sharper `(159/160)^{19}` is not needed).
-/

namespace DigitSums

open Finset

/-- `e(-y) + e(y) = 2 cos 2πy`. -/
theorem ee_neg_add_ee (y : ℝ) :
    ee (-y) + ee y = ((2 * Real.cos (2 * Real.pi * y) : ℝ) : ℂ) := by
  push_cast
  rw [Complex.two_cos]
  unfold ee
  rw [add_comm]
  congr 1 <;> congr 1 <;> push_cast <;> ring

/-- The two paths from a free position to carry `1 - b` two positions later combine to
`|1 + 2 cos π(2α + 2τ)|`. -/
theorem norm_free (α τ : ℝ) :
    ‖ee τ * (ee (-α) + ee (α + 2 * τ)) + ee (2 * τ)‖ =
        |1 + 2 * Real.cos (Real.pi * (2 * α + 2 * τ))| ∧
      ‖(ee (-α) + ee (α + 2 * τ)) + ee τ‖ = |1 + 2 * Real.cos (Real.pi * (2 * α + 2 * τ))| := by
  have hc : Real.cos (Real.pi * (2 * α + 2 * τ)) = Real.cos (2 * Real.pi * (α + τ)) := by
    congr 1; ring
  have key : ‖1 + (ee (-(α + τ)) + ee (α + τ))‖ =
      |1 + 2 * Real.cos (Real.pi * (2 * α + 2 * τ))| := by
    rw [ee_neg_add_ee, hc, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs]
  constructor
  · rw [show ee τ * (ee (-α) + ee (α + 2 * τ)) + ee (2 * τ) =
        ee (2 * τ) * (1 + (ee (-(α + τ)) + ee (α + τ))) by
      simp only [mul_add, mul_one, ← ee_add]; ring_nf]
    rw [norm_mul, norm_ee, one_mul, key]
  · rw [show (ee (-α) + ee (α + 2 * τ)) + ee τ = ee τ * (1 + (ee (-(α + τ)) + ee (α + τ))) by
      simp only [mul_add, mul_one, ← ee_add]; ring_nf]
    rw [norm_mul, norm_ee, one_mul, key]

theorem norm_stuck_le (α x : ℝ) : ‖ee (-α) + ee (α + x)‖ ≤ 2 := by
  rw [norm_ee_add_ee]
  have := Real.abs_cos_le_one (Real.pi * (α + x - -α))
  linarith

theorem bound2 (Sf Sg Φ Ψ : ℂ) {B c : ℝ} (hΦ : ‖Φ‖ = B) (hΨ : ‖Ψ‖ ≤ c) :
    ‖Sf * Φ + Sg * Ψ‖ ≤ ‖Sf‖ * B + c * ‖Sg‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hΦ]
  have := mul_le_mul_of_nonneg_left hΨ (norm_nonneg Sg)
  nlinarith [norm_nonneg Sg]

/-- **The two-step rules.** -/
theorem twostep (M : ℕ) (α t : ℝ) (j : ℕ) :
    ‖Ssum M α t (j + 2) (bit M (j + 1))‖ ≤ ‖Ssum M α t j (bit M j)‖ +
        (if bit M (j + 1) ≠ bit M j then 2 * ‖Ssum M α t j (1 - bit M j)‖ else 0) ∧
      ‖Ssum M α t (j + 2) (1 - bit M (j + 1))‖ ≤
        ‖Ssum M α t j (bit M j)‖ * |1 + 2 * Real.cos (Real.pi * (2 * α + t * 2 ^ (j + 1)))| +
          (if bit M (j + 1) = bit M j then 4 else 2) * ‖Ssum M α t j (1 - bit M j)‖ := by
  set τ := t * 2 ^ j with hτ
  have h2τ : t * 2 ^ (j + 1) = 2 * τ := by rw [hτ, pow_succ]; ring
  have hs := fun c (hc : c ≤ 1) => Ssum_succ M α t (j + 1) c hc
  have hs0 := fun c (hc : c ≤ 1) => Ssum_succ M α t j c hc
  have hmj := bit_le_one M j
  have hb := bit_le_one M (j + 1)
  have hfree := norm_free α τ
  have hst0 := norm_stuck_le α τ
  have hst1 := norm_stuck_le α (2 * τ)
  have h44 : ‖(ee (-α) + ee (α + τ)) * (ee (-α) + ee (α + 2 * τ))‖ ≤ 4 := by
    rw [norm_mul]; nlinarith [norm_nonneg (ee (-α) + ee (α + τ)),
      norm_nonneg (ee (-α) + ee (α + 2 * τ))]
  have h21 : ‖(ee (-α) + ee (α + τ)) * ee (2 * τ)‖ ≤ 2 := by
    rw [norm_mul, norm_ee, mul_one]; exact hst0
  have h1 : ‖ee τ * ee (2 * τ)‖ = 1 := by rw [norm_mul, norm_ee, norm_ee, mul_one]
  rw [h2τ, show j + 2 = j + 1 + 1 by ring]
  rcases (by omega : bit M j = 0 ∨ bit M j = 1) with hm | hm <;>
  rcases (by omega : bit M (j + 1) = 0 ∨ bit M (j + 1) = 1) with hb' | hb' <;>
  (rw [hb', hm]
   simp only [hs 0 (by norm_num), hs 1 le_rfl, hs0 0 (by norm_num), hs0 1 le_rfl, hb', hm, h2τ,
     ← hτ]
   simp only [ne_eq, zero_ne_one, one_ne_zero, not_true_eq_false, not_false_eq_true,
     ↓reduceIte, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, ee_zero, zero_add, add_zero,
     show (1 : ℕ) - 1 = 0 from rfl, show (1 : ℕ) - 0 = 1 from rfl]
   constructor)
  · exact le_rfl
  · refine le_trans (le_of_eq (congrArg norm ?_)) (bound2 (Ssum M α t j 0) (Ssum M α t j 1) _ _
      hfree.1 h44)
    ring
  · refine le_trans (le_of_eq (congrArg norm ?_)) ((bound2 (Ssum M α t j 0) (Ssum M α t j 1) _ _
      h1 h21).trans_eq (by ring))
    ring
  · refine le_trans (le_of_eq (congrArg norm ?_)) (bound2 (Ssum M α t j 0) (Ssum M α t j 1) _ _
      hfree.2 hst0)
    ring
  · refine le_trans (le_of_eq (congrArg norm ?_))
      ((bound2 (B := 1) (c := 2) (Ssum M α t j 1) (Ssum M α t j 0) 1 _
      (by simp) hst0).trans_eq (by ring))
    ring
  · refine le_trans (le_of_eq (congrArg norm ?_)) (bound2 (Ssum M α t j 1) (Ssum M α t j 0) _ _
      hfree.1 h21)
    ring
  · rw [norm_mul, norm_mul, norm_ee, norm_ee, mul_one, mul_one]
  · refine le_trans (le_of_eq (congrArg norm ?_)) (bound2 (Ssum M α t j 1) (Ssum M α t j 0) _ _
      hfree.2 h44)
    ring

/-! ### Stage 2: the bounding matrices -/

/-- One pair `K_i` of the bounding matrices, acting on (free, stuck) masses: `e` says the pair has
no boundary inside (`m_{2i+1} = m_{2i}`), `d` that there is none just after it
(`m_{2i+2} = m_{2i+1}`), `a = |1 + 2 C_{2i+1}|/4`. -/
noncomputable def Kstep (a : ℝ) (e d : Bool) (y : ℝ × ℝ) : ℝ × ℝ :=
  if d then (y.1 / 4 + (if e then 0 else y.2 / 2), a * y.1 + (if e then y.2 else y.2 / 2))
  else (a * y.1 + (if e then y.2 else y.2 / 2), y.1 / 4 + (if e then 0 else y.2 / 2))

/-- The majorant trajectory of the pairs `i, i + 1, …` from `y`. -/
noncomputable def traj (a : ℕ → ℝ) (e d : ℕ → Bool) (i : ℕ) (y : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => y
  | n + 1 => Kstep (a (i + n)) (e (i + n)) (d (i + n)) (traj a e d i y n)

theorem Kstep_add (a : ℝ) (e d : Bool) (y y' : ℝ × ℝ) :
    Kstep a e d (y + y') = Kstep a e d y + Kstep a e d y' := by
  unfold Kstep
  cases e <;> cases d <;> simp only [Prod.fst_add, Prod.snd_add, Bool.false_eq_true, ↓reduceIte,
    Prod.mk_add_mk] <;> ext <;> simp <;> ring

theorem Kstep_smul (a c : ℝ) (e d : Bool) (y : ℝ × ℝ) :
    Kstep a e d (c • y) = c • Kstep a e d y := by
  unfold Kstep
  cases e <;> cases d <;> simp only [Prod.smul_fst, Prod.smul_snd, Bool.false_eq_true, ↓reduceIte,
    Prod.smul_mk, smul_eq_mul] <;> ext <;> simp <;> ring

theorem traj_lin (a : ℕ → ℝ) (e d : ℕ → Bool) (i : ℕ) (p q : ℝ) (n : ℕ) :
    traj a e d i (p, q) n = p • traj a e d i (1, 0) n + q • traj a e d i (0, 1) n := by
  induction n with
  | zero => simp [traj]
  | succ n ih => rw [traj, traj, traj, ih, Kstep_add, Kstep_smul, Kstep_smul]

theorem traj_split (a : ℕ → ℝ) (e d : ℕ → Bool) (i : ℕ) (y : ℝ × ℝ) (n m : ℕ) :
    traj a e d i y (n + m) = traj a e d (i + n) (traj a e d i y n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← add_assoc, traj, ih, traj, add_assoc]

/-- The total mass after one pair: `(1/4 + a) p + q` (column sums `1/4 + a` and `1`). -/
theorem tot_Kstep (a : ℝ) (e d : Bool) (y : ℝ × ℝ) :
    (Kstep a e d y).1 + (Kstep a e d y).2 = (1 / 4 + a) * y.1 + y.2 := by
  unfold Kstep
  cases e <;> cases d <;> simp <;> ring

theorem Kstep_nonneg {a : ℝ} (ha : 0 ≤ a) (e d : Bool) {y : ℝ × ℝ} (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) :
    0 ≤ (Kstep a e d y).1 ∧ 0 ≤ (Kstep a e d y).2 := by
  unfold Kstep
  cases e <;> cases d <;> simp <;> constructor <;> positivity

theorem Kstep_mono {a : ℝ} (ha : 0 ≤ a) (e d : Bool) {y y' : ℝ × ℝ} (h1 : y.1 ≤ y'.1)
    (h2 : y.2 ≤ y'.2) : (Kstep a e d y).1 ≤ (Kstep a e d y').1 ∧
      (Kstep a e d y).2 ≤ (Kstep a e d y').2 := by
  unfold Kstep
  cases e <;> cases d <;> simp <;> constructor <;> nlinarith

theorem traj_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (e d : ℕ → Bool) (i : ℕ) {y : ℝ × ℝ}
    (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) : ∀ n, 0 ≤ (traj a e d i y n).1 ∧ 0 ≤ (traj a e d i y n).2
  | 0 => ⟨h1, h2⟩
  | n + 1 => by
    have := traj_nonneg ha e d i h1 h2 n
    exact Kstep_nonneg (ha _) _ _ this.1 this.2

/-- The total mass does not increase (all `a ≤ 3/4`). -/
theorem tot_traj_le {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (ha' : ∀ k, a k ≤ 3 / 4) (e d : ℕ → Bool)
    (i : ℕ) {y : ℝ × ℝ} (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) :
    ∀ n, (traj a e d i y n).1 + (traj a e d i y n).2 ≤ y.1 + y.2
  | 0 => le_rfl
  | n + 1 => by
    have ih := tot_traj_le ha ha' e d i h1 h2 n
    have hn := traj_nonneg ha e d i h1 h2 n
    rw [traj, tot_Kstep]
    nlinarith [ha' (i + n)]

/-- **Free mass**: over two consecutive pairs, one of them good, a free mass `p` leaves total mass
at most `79/80 p`. -/
theorem free_two {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (ha' : ∀ k, a k ≤ 3 / 4) (e d : ℕ → Bool)
    (i : ℕ) (hgood : a i ≤ 7 / 10 ∨ a (i + 1) ≤ 7 / 10) :
    (traj a e d i (1, 0) 2).1 + (traj a e d i (1, 0) 2).2 ≤ 79 / 80 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, traj, tot_Kstep]
  simp only [traj, Kstep, add_zero]
  have h0 := ha i; have h1 := ha (i + 1); have h0' := ha' i; have h1' := ha' (i + 1)
  cases e i <;> cases d i <;> simp <;> rcases hgood with h | h <;> nlinarith

theorem tot_traj_mono {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (ha' : ∀ k, a k ≤ 3 / 4) (e d : ℕ → Bool)
    (i : ℕ) {y : ℝ × ℝ} (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) {n m : ℕ} (hnm : n ≤ m) :
    (traj a e d i y m).1 + (traj a e d i y m).2 ≤ (traj a e d i y n).1 + (traj a e d i y n).2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [traj_split]
  have hn := traj_nonneg ha e d i h1 h2 n
  exact tot_traj_le ha ha' e d _ hn.1 hn.2 r

/-- After two pairs from `(p, q)` with a good pair among them: total at most `79/80 p + q`. -/
theorem two_pairs {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (ha' : ∀ k, a k ≤ 3 / 4) (e d : ℕ → Bool)
    (i : ℕ) (hgood : a i ≤ 7 / 10 ∨ a (i + 1) ≤ 7 / 10) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (traj a e d i (p, q) 2).1 + (traj a e d i (p, q) 2).2 ≤ 79 / 80 * p + q := by
  rw [traj_lin]
  have hf := free_two ha ha' e d i hgood
  have hs := tot_traj_le ha ha' e d i (y := (0, 1)) le_rfl zero_le_one 2
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hs ⊢
  nlinarith

theorem traj_const_stuck {a : ℕ → ℝ} (e d : ℕ → Bool) {i istar : ℕ}
    (hnb : ∀ k, i ≤ k → k < istar → e k = true ∧ d k = true) :
    ∀ n, n ≤ istar - i → traj a e d i (0, 1) n = (0, 1)
  | 0, _ => rfl
  | n + 1, hn => by
    rw [traj, traj_const_stuck e d hnb n (by omega)]
    obtain ⟨he, hd⟩ := hnb (i + n) (by omega) (by omega)
    simp [Kstep, he, hd]

/-- **Stuck mass**: with no boundary in the pairs `i, …, i* - 1` and one inside or just after `i*`,
a stuck mass `1` leaves total mass at most `159/160` after `i* - i + 3` pairs. -/
theorem stuck_block {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (ha' : ∀ k, a k ≤ 3 / 4) (e d : ℕ → Bool)
    {i istar : ℕ} (hi : i ≤ istar) (hnb : ∀ k, i ≤ k → k < istar → e k = true ∧ d k = true)
    (hb : e istar = false ∨ d istar = false)
    (hgood : a (istar + 1) ≤ 7 / 10 ∨ a (istar + 1 + 1) ≤ 7 / 10) :
    (traj a e d i (0, 1) (istar - i + 3)).1 + (traj a e d i (0, 1) (istar - i + 3)).2 ≤
      159 / 160 := by
  have h0 := traj_const_stuck (a := a) e d hnb (istar - i) le_rfl
  have hy : traj a e d i (0, 1) (istar - i + 1) =
      Kstep (a istar) (e istar) (d istar) (0, 1) := by
    rw [traj, h0, show i + (istar - i) = istar by omega]
  rw [show istar - i + 3 = (istar - i + 1) + 2 by omega, traj_split, hy,
    show i + (istar - i + 1) = istar + 1 by omega]
  set y := Kstep (a istar) (e istar) (d istar) (0, 1) with hydef
  have hyv : y = (1 / 2, 1 / 2) ∨ y = (1, 0) := by
    rw [hydef]
    rcases hb with h | h
    · left; cases d istar <;> simp [Kstep, h]
    · cases e istar
      · left; simp [Kstep, h]
      · right; simp [Kstep, h]
  have h2 := fun (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) =>
    two_pairs ha ha' e d (istar + 1) hgood hp hq (p := p) (q := q)
  rcases hyv with hv | hv <;> rw [hv]
  · have := h2 (1 / 2) (1 / 2) (by norm_num) (by norm_num); linarith
  · have := h2 1 0 (by norm_num) le_rfl; linarith

/-- **A block of pairs**: if the block `i, …, i + B - 1` has a boundary at a pair `i*` with
`i* + 3 ≤ i + B` and none before it, the total mass drops by `159/160`. -/
theorem block_le {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (ha' : ∀ k, a k ≤ 3 / 4)
    (hgood : ∀ k, a k ≤ 7 / 10 ∨ a (k + 1) ≤ 7 / 10) (e d : ℕ → Bool) {i B : ℕ}
    (hbd : ∃ istar, i ≤ istar ∧ istar + 3 ≤ i + B ∧
      (∀ k, i ≤ k → k < istar → e k = true ∧ d k = true) ∧ (e istar = false ∨ d istar = false))
    {y : ℝ × ℝ} (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) :
    (traj a e d i y B).1 + (traj a e d i y B).2 ≤ 159 / 160 * (y.1 + y.2) := by
  obtain ⟨istar, hi, hiB, hnb, hb⟩ := hbd
  have hf : (traj a e d i (1, 0) B).1 + (traj a e d i (1, 0) B).2 ≤ 79 / 80 :=
    (tot_traj_mono ha ha' e d i (y := (1, 0)) zero_le_one le_rfl (show 2 ≤ B by omega)).trans
      (free_two ha ha' e d i (hgood i))
  have hs : (traj a e d i (0, 1) B).1 + (traj a e d i (0, 1) B).2 ≤ 159 / 160 :=
    (tot_traj_mono ha ha' e d i (y := (0, 1)) le_rfl zero_le_one
      (show istar - i + 3 ≤ B by omega)).trans
      (stuck_block ha ha' e d hi hnb hb (hgood (istar + 1)))
  rw [show y = (y.1, y.2) from rfl, traj_lin]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  nlinarith

/-- The true masses are dominated by the majorant trajectory. -/
theorem dominate {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (e d : ℕ → Bool) (x : ℕ → ℝ × ℝ) (i : ℕ)
    (hstep : ∀ k, (x (k + 1)).1 ≤ (Kstep (a k) (e k) (d k) (x k)).1 ∧
      (x (k + 1)).2 ≤ (Kstep (a k) (e k) (d k) (x k)).2) :
    ∀ n, (x (i + n)).1 ≤ (traj a e d i (x i) n).1 ∧ (x (i + n)).2 ≤ (traj a e d i (x i) n).2
  | 0 => ⟨le_rfl, le_rfl⟩
  | n + 1 => by
    have ih := dominate ha e d x i hstep n
    have hs := hstep (i + n)
    have hm := Kstep_mono (ha (i + n)) (e (i + n)) (d (i + n)) ih.1 ih.2
    rw [← add_assoc, traj]
    exact ⟨hs.1.trans hm.1, hs.2.trans hm.2⟩

/-- **Blocks**: over `S` blocks of `B` pairs, each with a boundary, the total mass drops by
`(159/160)^S`. -/
theorem blocks_le {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (ha' : ∀ k, a k ≤ 3 / 4)
    (hgood : ∀ k, a k ≤ 7 / 10 ∨ a (k + 1) ≤ 7 / 10) (e d : ℕ → Bool) (x : ℕ → ℝ × ℝ)
    (hx0 : ∀ k, 0 ≤ (x k).1 ∧ 0 ≤ (x k).2)
    (hstep : ∀ k, (x (k + 1)).1 ≤ (Kstep (a k) (e k) (d k) (x k)).1 ∧
      (x (k + 1)).2 ≤ (Kstep (a k) (e k) (d k) (x k)).2) (B S : ℕ)
    (hbd : ∀ s < S, ∃ istar, s * B ≤ istar ∧ istar + 3 ≤ s * B + B ∧
      (∀ k, s * B ≤ k → k < istar → e k = true ∧ d k = true) ∧
        (e istar = false ∨ d istar = false)) :
    (x (S * B)).1 + (x (S * B)).2 ≤ (159 / 160) ^ S * ((x 0).1 + (x 0).2) := by
  induction S with
  | zero => simp
  | succ S ih =>
    have ih' := ih (fun s hs => hbd s (by omega))
    have hdom := dominate ha e d x (S * B) hstep B
    have hbl := block_le ha ha' hgood e d (i := S * B) (B := B) (hbd S (by omega))
      (hx0 (S * B)).1 (hx0 (S * B)).2
    rw [show (S + 1) * B = S * B + B by ring]
    calc (x (S * B + B)).1 + (x (S * B + B)).2
        ≤ (traj a e d (S * B) (x (S * B)) B).1 + (traj a e d (S * B) (x (S * B)) B).2 :=
          add_le_add hdom.1 hdom.2
      _ ≤ 159 / 160 * ((x (S * B)).1 + (x (S * B)).2) := hbl
      _ ≤ 159 / 160 * ((159 / 160) ^ S * ((x 0).1 + (x 0).2)) :=
          mul_le_mul_of_nonneg_left ih' (by norm_num)
      _ = (159 / 160) ^ (S + 1) * ((x 0).1 + (x 0).2) := by ring

/-! ### Stage 4: the masses of the chain -/

/-- The normalized (free, stuck) masses at position `2k`:
`4^{-k} (|A_{2k}(m_{2k})|, |A_{2k}(1 - m_{2k})|)`. -/
noncomputable def massAt (M : ℕ) (α t : ℝ) (k : ℕ) : ℝ × ℝ :=
  (‖Ssum M α t (2 * k) (bit M (2 * k))‖ / 4 ^ k,
    ‖Ssum M α t (2 * k) (1 - bit M (2 * k))‖ / 4 ^ k)

/-- `a_k = |1 + 2 C_{2k+1}|/4`. -/
noncomputable def acoef (α t : ℝ) (k : ℕ) : ℝ :=
  |1 + 2 * Real.cos (Real.pi * (2 * α + t * 2 ^ (2 * k + 1)))| / 4

/-- No boundary inside pair `k`. -/
def ebit (M k : ℕ) : Bool := bit M (2 * k + 1) == bit M (2 * k)

/-- No boundary just after pair `k`. -/
def dbit (M k : ℕ) : Bool := bit M (2 * k + 2) == bit M (2 * k + 1)

theorem mass_step (M : ℕ) (α t : ℝ) (k : ℕ) :
    (massAt M α t (k + 1)).1 ≤ (Kstep (acoef α t k) (ebit M k) (dbit M k) (massAt M α t k)).1 ∧
      (massAt M α t (k + 1)).2 ≤
        (Kstep (acoef α t k) (ebit M k) (dbit M k) (massAt M α t k)).2 := by
  obtain ⟨tw1, tw2⟩ := twostep M α t (2 * k)
  have h4 : (4 : ℝ) ^ (k + 1) = 4 ^ k * 4 := pow_succ _ _
  have h4pos : (0 : ℝ) < 4 ^ k := by positivity
  have hm1 := bit_le_one M (2 * k)
  have hb1 := bit_le_one M (2 * k + 1)
  have hb'1 := bit_le_one M (2 * k + 2)
  have hA0 : 0 ≤ |1 + 2 * Real.cos (Real.pi * (2 * α + t * 2 ^ (2 * k + 1)))| := abs_nonneg _
  have hf0 := norm_nonneg (Ssum M α t (2 * k) 0)
  have hg0 := norm_nonneg (Ssum M α t (2 * k) 1)
  unfold massAt Kstep acoef ebit dbit
  rw [show 2 * (k + 1) = 2 * k + 2 by ring, h4]
  rcases (by omega : bit M (2 * k) = 0 ∨ bit M (2 * k) = 1) with hm | hm <;>
  rcases (by omega : bit M (2 * k + 1) = 0 ∨ bit M (2 * k + 1) = 1) with hb | hb <;>
  rcases (by omega : bit M (2 * k + 2) = 0 ∨ bit M (2 * k + 2) = 1) with hb' | hb' <;>
  simp only [hm, hb, hb'] at tw1 tw2 ⊢ <;>
  simp at tw1 tw2 ⊢ <;>
  constructor <;>
  (rw [div_le_iff₀ (by positivity)]; field_simp; nlinarith)

/-! ### Stage 5: good pairs near `α = 1/2` -/

theorem cos_pi_mul_le {c : ℝ} (hlo : 0.47 ≤ Real.pi * c) (hhi : Real.pi * c ≤ 1)
    {B : ℝ} (hB : 1 - (0.47 : ℝ) ^ 2 / 2 + (Real.pi * c) ^ 4 * (5 / 96) ≤ B) :
    Real.cos (Real.pi * c) ≤ B := by
  set x := Real.pi * c
  have hx0 : 0 ≤ x := by positivity
  have hb := Real.cos_bound (show |x| ≤ 1 by rw [abs_of_nonneg hx0]; exact hhi)
  rw [abs_of_nonneg hx0] at hb
  have h1 := (abs_le.1 hb).2
  have h2 : (0.47 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hlo 2
  linarith

theorem cos_015 : Real.cos (Real.pi * 0.15) ≤ 0.9 := by
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  apply cos_pi_mul_le (by nlinarith) (by nlinarith)
  have : (Real.pi * 0.15) ^ 4 ≤ (0.4725 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) 4
  nlinarith

theorem cos_016 : Real.cos (Real.pi * 0.16) ≤ 0.9 := by
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  apply cos_pi_mul_le (by nlinarith) (by nlinarith)
  have : (Real.pi * 0.16) ^ 4 ≤ (0.504 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) 4
  nlinarith

/-- `cos πx > 0.9` forces `x` within `0.15` of an even integer. -/
theorem near_even {x : ℝ} (h : 0.9 < Real.cos (Real.pi * x)) :
    ∃ K : ℤ, |x - 2 * K| < 0.15 := by
  refine ⟨round (x / 2), ?_⟩
  set w := x - 2 * (round (x / 2) : ℝ) with hw
  have hw1 : |w| ≤ 1 := by
    have := abs_sub_round (x / 2)
    rw [hw, show x - 2 * (round (x / 2) : ℝ) = 2 * (x / 2 - round (x / 2)) by ring, abs_mul]
    norm_num; linarith
  by_contra hc
  push Not at hc
  have hcos : Real.cos (Real.pi * x) = Real.cos (Real.pi * |w|) := by
    have e1 : Real.pi * |w| = |Real.pi * w| := by rw [abs_mul, abs_of_pos Real.pi_pos]
    rw [e1, Real.cos_abs, ← Real.cos_add_int_mul_two_pi (Real.pi * w) (round (x / 2))]
    congr 1; rw [hw]; ring
  have hle : Real.cos (Real.pi * |w|) ≤ Real.cos (Real.pi * 0.15) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  linarith [cos_015]

theorem cos_odd_shift (J : ℤ) (y : ℝ) :
    Real.cos (Real.pi * (2 * J + 1 + y)) = -Real.cos (Real.pi * y) := by
  rw [show Real.pi * (2 * J + 1 + y) = Real.pi * y + Real.pi + J * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.cos_add_pi]

/-- **Good pairs**: for `‖α - 1/2‖ ≤ 0.04`, if `cos πψ > 0.9` then `cos π(4ψ - 6α) ≤ 0.9`. -/
theorem good_pair_trig {α ψ : ℝ} (hα : dnorm (α - 1 / 2) ≤ 0.04)
    (h : 0.9 < Real.cos (Real.pi * ψ)) : Real.cos (Real.pi * (4 * ψ - 6 * α)) ≤ 0.9 := by
  obtain ⟨K, hK⟩ := near_even h
  set k0 := round (α - 1 / 2)
  set δ := α - 1 / 2 - k0 with hδ
  have hδ1 : |δ| ≤ 0.04 := hα
  set y := 4 * (ψ - 2 * K) - 6 * δ with hy
  have hy1 : |y| ≤ 0.84 := by
    rw [hy]
    have := abs_sub (4 * (ψ - 2 * K)) (6 * δ)
    rw [abs_mul, abs_mul] at this
    norm_num at this
    linarith
  rw [show 4 * ψ - 6 * α = 2 * ((4 * K - 3 * k0 - 2 : ℤ) : ℝ) + 1 + y by
    rw [hy, hδ]; push_cast; ring, cos_odd_shift]
  have hge : Real.cos (Real.pi * 0.84) ≤ Real.cos (Real.pi * y) := by
    rw [← Real.cos_abs (Real.pi * y), abs_mul, abs_of_pos Real.pi_pos]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  have h084 : Real.cos (Real.pi * 0.84) = -Real.cos (Real.pi * 0.16) := by
    rw [show Real.pi * 0.84 = Real.pi - Real.pi * 0.16 by ring, Real.cos_pi_sub]
  linarith [cos_016]

theorem acoef_nonneg (α t : ℝ) (k : ℕ) : 0 ≤ acoef α t k := by unfold acoef; positivity

theorem acoef_le (α t : ℝ) (k : ℕ) : acoef α t k ≤ 3 / 4 := by
  unfold acoef
  have h1 := Real.neg_one_le_cos (Real.pi * (2 * α + t * 2 ^ (2 * k + 1)))
  have h2 := Real.cos_le_one (Real.pi * (2 * α + t * 2 ^ (2 * k + 1)))
  rw [div_le_iff₀ (by norm_num), abs_le]; constructor <;> linarith

theorem acoef_good {α t : ℝ} (hα : dnorm (α - 1 / 2) ≤ 0.04) (k : ℕ) :
    acoef α t k ≤ 7 / 10 ∨ acoef α t (k + 1) ≤ 7 / 10 := by
  have hc : ∀ j, Real.cos (Real.pi * (2 * α + t * 2 ^ (2 * j + 1))) ≤ 0.9 →
      acoef α t j ≤ 7 / 10 := by
    intro j hj
    unfold acoef
    have h1 := Real.neg_one_le_cos (Real.pi * (2 * α + t * 2 ^ (2 * j + 1)))
    rw [div_le_iff₀ (by norm_num), abs_le]; constructor <;> linarith
  by_cases h : Real.cos (Real.pi * (2 * α + t * 2 ^ (2 * k + 1))) ≤ 0.9
  · exact Or.inl (hc k h)
  · right
    apply hc
    have := good_pair_trig (ψ := 2 * α + t * 2 ^ (2 * k + 1)) hα (lt_of_not_ge h)
    rwa [show 4 * (2 * α + t * 2 ^ (2 * k + 1)) - 6 * α = 2 * α + t * 2 ^ (2 * (k + 1) + 1) by
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, pow_add]; ring] at this

/-! ### Stage 6: boundaries from the absence of long runs -/

/-- No `R + 1` consecutive equal binary digits of `n` among the positions `0, …, Q - 1`. -/
def NoRun (n Q R : ℕ) : Prop :=
  ∀ p, p + R < Q → ∃ q, p ≤ q ∧ q < p + R ∧ bit n q ≠ bit n (q + 1)

theorem bit_shift_mod {n κ lam p : ℕ} (hp : p < lam) :
    bit (n / 2 ^ κ % 2 ^ lam) p = bit n (κ + p) := by
  rw [bit_mod_two_pow hp]
  unfold bit
  rw [Nat.div_div_eq_div_mul, ← pow_add]

/-- Every block of `B = ⌊(R - 1)/2⌋ + 3` pairs inside the digits has a first boundary. -/
theorem boundary_block {n Q R κ lam i : ℕ} (hrun : NoRun n Q R) (hlam : κ + lam ≤ Q)
    (hi : 2 * i + R < lam) :
    ∃ istar, i ≤ istar ∧ istar + 3 ≤ i + ((R - 1) / 2 + 3) ∧
      (∀ k, i ≤ k → k < istar → ebit (n / 2 ^ κ % 2 ^ lam) k = true ∧
        dbit (n / 2 ^ κ % 2 ^ lam) k = true) ∧
      (ebit (n / 2 ^ κ % 2 ^ lam) istar = false ∨ dbit (n / 2 ^ κ % 2 ^ lam) istar = false) := by
  classical
  set m := n / 2 ^ κ % 2 ^ lam with hm
  obtain ⟨q', hq1, hq2, hq3⟩ := hrun (κ + 2 * i) (by omega)
  have hP : ∃ q, 2 * i ≤ q ∧ q < 2 * i + R ∧ bit m q ≠ bit m (q + 1) := by
    refine ⟨q' - κ, by omega, by omega, ?_⟩
    rw [hm, bit_shift_mod (by omega), bit_shift_mod (by omega), show κ + (q' - κ) = q' by omega,
      show κ + (q' - κ + 1) = q' + 1 by omega]
    exact hq3
  have hspec := Nat.find_spec hP
  have hmin : ∀ q < Nat.find hP, ¬ (2 * i ≤ q ∧ q < 2 * i + R ∧ bit m q ≠ bit m (q + 1)) :=
    fun q hq => Nat.find_min hP hq
  set q0 := Nat.find hP with hq0
  refine ⟨q0 / 2, by omega, by omega, ?_, ?_⟩
  · intro k hk1 hk2
    have h1 := hmin (2 * k) (by omega)
    have h2 := hmin (2 * k + 1) (by omega)
    push Not at h1 h2
    have e1 : bit m (2 * k) = bit m (2 * k + 1) := h1 (by omega) (by omega)
    have e2 : bit m (2 * k + 1) = bit m (2 * k + 1 + 1) := h2 (by omega) (by omega)
    simp only [ebit, dbit, beq_iff_eq]
    exact ⟨e1.symm, e2.symm⟩
  · rcases Nat.mod_two_eq_zero_or_one q0 with h | h
    · left
      have e : 2 * (q0 / 2) = q0 := by omega
      simp only [ebit, beq_eq_false_iff_ne, e]
      exact fun h' => hspec.2.2 h'.symm
    · right
      have e : 2 * (q0 / 2) + 1 = q0 := by omega
      simp only [dbit, beq_eq_false_iff_ne, show 2 * (q0 / 2) + 2 = q0 + 1 by omega, e]
      exact hspec.2.2 ∘ Eq.symm

/-! ### Stage 7: the total mass and the lemma -/

theorem Wmass_succ (M : ℕ) (α t : ℝ) (n : ℕ) :
    ‖Ssum M α t (n + 1) 0‖ + ‖Ssum M α t (n + 1) 1‖ ≤
      2 * (‖Ssum M α t n 0‖ + ‖Ssum M α t n 1‖) := by
  rw [Ssum_succ M α t n 0 (by norm_num), Ssum_succ M α t n 1 le_rfl]
  have hm := bit_le_one M n
  have hst := norm_stuck_le α (t * 2 ^ n)
  rcases (by omega : bit M n = 0 ∨ bit M n = 1) with h | h <;> rw [h] <;>
    simp only [ne_eq, not_true_eq_false, zero_ne_one, one_ne_zero, not_false_eq_true,
      ↓reduceIte, zero_add, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, ee_zero]
  · have := norm_add_le (Ssum M α t n 1 * (ee (-α) + ee (α + t * 2 ^ n)))
      (Ssum M α t n 0 * ee (t * 2 ^ n))
    rw [norm_mul, norm_mul, norm_ee, mul_one] at this
    have := mul_le_mul_of_nonneg_left hst (norm_nonneg (Ssum M α t n 1))
    nlinarith [norm_nonneg (Ssum M α t n 0), norm_nonneg (Ssum M α t n 1)]
  · have := norm_add_le (Ssum M α t n 0 * (ee (-α) + ee (α + t * 2 ^ n))) (Ssum M α t n 1)
    rw [norm_mul] at this
    rw [norm_mul, norm_ee, mul_one]
    have := mul_le_mul_of_nonneg_left hst (norm_nonneg (Ssum M α t n 0))
    nlinarith [norm_nonneg (Ssum M α t n 0), norm_nonneg (Ssum M α t n 1)]

theorem Wmass_mono (M : ℕ) (α t : ℝ) {a b : ℕ} (hab : a ≤ b) :
    (‖Ssum M α t b 0‖ + ‖Ssum M α t b 1‖) / 2 ^ b ≤
      (‖Ssum M α t a 0‖ + ‖Ssum M α t a 1‖) / 2 ^ a := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction r with
  | zero => simp
  | succ r ih =>
    refine le_trans ?_ (ih (by omega))
    rw [← add_assoc, div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
    have := Wmass_succ M α t (a + r)
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (a + r)]

theorem tot_massAt (M : ℕ) (α t : ℝ) (k : ℕ) :
    (massAt M α t k).1 + (massAt M α t k).2 =
      (‖Ssum M α t (2 * k) 0‖ + ‖Ssum M α t (2 * k) 1‖) / 2 ^ (2 * k) := by
  unfold massAt
  rw [pow_mul, show ((2 : ℝ) ^ 2) = 4 by norm_num, ← add_div]
  have := bit_le_one M (2 * k)
  rcases (by omega : bit M (2 * k) = 0 ∨ bit M (2 * k) = 1) with h | h <;> simp [h, add_comm]

theorem tot_massAt_zero (M : ℕ) (α t : ℝ) : (massAt M α t 0).1 + (massAt M α t 0).2 = 1 := by
  rw [tot_massAt]; simp [Ssum_zero]

/-- `⌊λ/(R+5)⌋ - 1 ≤ ⌊(⌊λ/2⌋ - 1)/B⌋` for `B = ⌊(R-1)/2⌋ + 3`. -/
theorem exp_count {lam R : ℕ} (hR : 1 ≤ R) :
    lam / (R + 5) - 1 ≤ (lam / 2 - 1) / ((R - 1) / 2 + 3) := by
  obtain ⟨B, hB⟩ : ∃ B, B = (R - 1) / 2 + 3 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = lam / (R + 5) := ⟨_, rfl⟩
  rw [← hB, ← hs]
  have hB0 : 0 < B := by omega
  have h2B : 2 * B ≤ R + 5 := by omega
  rcases Nat.eq_zero_or_pos s with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  rw [Nat.le_div_iff_mul_le hB0]
  have hsR : s * (R + 5) ≤ lam := by rw [hs]; exact Nat.div_mul_le_self lam (R + 5)
  have h1 : (s - 1) * (2 * B) ≤ (s - 1) * (R + 5) := Nat.mul_le_mul_left _ h2B
  have h2 : (s - 1) * (R + 5) + (R + 5) = s * (R + 5) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
  have h3 : (s - 1) * (2 * B) = 2 * ((s - 1) * B) := by ring
  omega

theorem div_two_pow_lt {Q n κ : ℕ} (hn : n < 2 ^ Q) : n / 2 ^ κ < 2 ^ (Q - κ) := by
  rcases lt_or_ge κ Q with hκ | hκ
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show Q - κ + κ = Q by omega]; exact hn
  · rw [show Q - κ = 0 by omega,
      Nat.div_eq_of_lt (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hκ))]
    norm_num

/-- **Case `λ ≤ Q'`** of Lemma A′. -/
theorem Ap_low {Q n R κ lam : ℕ} (hR : 1 ≤ R) (hrun : NoRun n Q R) (hn : n < 2 ^ Q)
    (hlam : lam ≤ Q - κ) {α : ℝ} (hα : dnorm (α - 1 / 2) ≤ 0.04) (t : ℝ) :
    ‖∑ u ∈ range (2 ^ lam), fA (Q - κ) (n / 2 ^ κ) α u * ee (-(u * t))‖ ≤
      2 ^ lam * (159 / 160) ^ ((lam / 2 - 1) / ((R - 1) / 2 + 3)) := by
  obtain ⟨B, hB⟩ : ∃ B, B = (R - 1) / 2 + 3 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = (lam / 2 - 1) / B := ⟨_, rfl⟩
  rw [← hB, ← hS]
  set m := n / 2 ^ κ % 2 ^ lam with hm
  have h1 := sum_le_Ssum hlam (div_two_pow_lt (κ := κ) hn) α t
  have hB0 : 0 < B := by omega
  have hSB : S * B ≤ lam / 2 - 1 := by rw [hS]; exact Nat.div_mul_le_self _ _
  have hW := Wmass_mono m α (-t) (show 2 * (S * B) ≤ lam by omega)
  rw [← tot_massAt] at hW
  have hbd : ∀ s < S, ∃ istar, s * B ≤ istar ∧ istar + 3 ≤ s * B + B ∧
      (∀ k, s * B ≤ k → k < istar → ebit m k = true ∧ dbit m k = true) ∧
        (ebit m istar = false ∨ dbit m istar = false) := by
    intro s hs
    have hsB : (s + 1) * B ≤ S * B := Nat.mul_le_mul_right B hs
    rw [add_mul, one_mul] at hsB
    have h2B : R + 4 ≤ 2 * B := by omega
    have := boundary_block (n := n) (Q := Q) (R := R) (κ := κ) (lam := lam) (i := s * B) hrun
      (by omega) (by omega)
    rw [← hB] at this
    exact this
  have hbl := blocks_le (a := acoef α (-t)) (fun k => acoef_nonneg _ _ k)
    (fun k => acoef_le _ _ k) (acoef_good hα) (ebit m) (dbit m) (massAt m α (-t))
    (fun k => ⟨by unfold massAt; positivity, by unfold massAt; positivity⟩)
    (mass_step m α (-t)) B S hbd
  rw [tot_massAt_zero, mul_one] at hbl
  have h2 : (0 : ℝ) < 2 ^ lam := by positivity
  calc ‖∑ u ∈ range (2 ^ lam), fA (Q - κ) (n / 2 ^ κ) α u * ee (-(u * t))‖
      ≤ ‖Ssum m α (-t) lam 0‖ + ‖Ssum m α (-t) lam 1‖ := h1
    _ = 2 ^ lam * ((‖Ssum m α (-t) lam 0‖ + ‖Ssum m α (-t) lam 1‖) / 2 ^ lam) := by
        field_simp
    _ ≤ 2 ^ lam * (159 / 160) ^ S :=
        mul_le_mul_of_nonneg_left (hW.trans hbl) h2.le

theorem dnorm_half : dnorm (1 / 2 : ℝ) = 1 / 2 := by
  unfold dnorm
  rw [show round (1 / 2 : ℝ) = 1 by rw [round_eq]; norm_num]
  norm_num

/-- **Lemma A′** (Paper III): for `0 ≤ n < 2^Q` without `R + 1` equal consecutive digits below
position `Q`, `‖α - 1/2‖ ≤ 0.04`, all `κ`, `λ` and real `t`,
`|Σ_{u < 2^λ} f(u 2^κ) e(-u t)| ≤ 2^λ (159/160)^{⌊λ/(R+5)⌋ - 2}`. -/
theorem lemmaAprime {Q n R : ℕ} (hn : n < 2 ^ Q) (hR : 1 ≤ R) (hrun : NoRun n Q R) {α : ℝ}
    (hα : dnorm (α - 1 / 2) ≤ 0.04) (κ lam : ℕ) (t : ℝ) :
    ‖∑ u ∈ range (2 ^ lam), fA Q n α (u * 2 ^ κ) * ee (-(u * t))‖ ≤
      2 ^ lam * (159 / 160) ^ (lam / (R + 5) - 2) := by
  set Q' := Q - κ with hQ'
  set N' := n / 2 ^ κ with hN'def
  have hN' : N' < 2 ^ Q' := div_two_pow_lt hn
  have hc0 : (0 : ℝ) ≤ 159 / 160 := by norm_num
  have hc1 : (159 / 160 : ℝ) ≤ 1 := by norm_num
  have hred : ∑ u ∈ range (2 ^ lam), fA Q n α (u * 2 ^ κ) * ee (-(u * t)) =
      ee (-(α * s (n % 2 ^ κ))) * ∑ u ∈ range (2 ^ lam), fA Q' N' α u * ee (-(u * t)) := by
    rw [mul_sum]; apply sum_congr rfl; intro u _; rw [fA_dilate hn]; ring
  rw [hred, norm_mul, norm_ee, one_mul]
  rcases le_or_gt lam Q' with hlam | hlam
  · refine (Ap_low hR hrun hn hlam hα t).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc0 hc1 ?_) (by positivity))
    have := exp_count (lam := lam) hR
    omega
  · set k := lam - Q' with hk
    set θ : ℝ := -(2 ^ Q' * t) with hθ
    have hsplit : ∑ u ∈ range (2 ^ lam), fA Q' N' α u * ee (-(u * t)) =
        (∑ u ∈ range (2 ^ Q'), fA Q' N' α u * ee (-(u * t))) *
          ∑ v ∈ range (2 ^ k), ee (α * s v + θ * v) := by
      rw [show 2 ^ lam = 2 ^ Q' * 2 ^ k by rw [← pow_add]; congr 1; omega, sum_range_mul_split,
        sum_mul]
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro i hi
      apply sum_congr rfl; intro v _
      have hi' : i < 2 ^ Q' := mem_range.1 hi
      have hf : fA Q' N' α (i + 2 ^ Q' * v) = fA Q' N' α i * ee (α * s v) := by
        unfold fA DQ
        rw [s_add_two_pow_mul hi', RQ_congr (y := i) (by rw [Nat.add_mul_mod_self_left]),
          ← ee_add]
        exact congrArg ee (by push_cast; ring)
      have he : ee (-(((i + 2 ^ Q' * v : ℕ) : ℝ) * t)) * ee (α * s v) =
          ee (-((i : ℝ) * t)) * ee (α * s v + θ * v) := by
        rw [← ee_add, ← ee_add]; exact congrArg ee (by rw [hθ]; push_cast; ring)
      rw [hf]
      linear_combination fA Q' N' α i * he
    rw [hsplit, norm_mul, sum_ee_digit, norm_prod]
    have h1 := Ap_low hR hrun hn (le_refl Q') hα t
    -- the product
    set z := dnorm α with hz
    have hz1 : z ≤ 1 / 2 := abs_sub_round _
    have hz046 : 0.46 ≤ z := by
      have h := dnorm_add_le α (1 / 2 - α)
      rw [show α + (1 / 2 - α) = 1 / 2 by ring, dnorm_half,
        show (1 / 2 : ℝ) - α = -(α - 1 / 2) by ring, dnorm_neg] at h
      linarith
    set a : ℕ → ℝ := fun j => |Real.cos (Real.pi * (α + 2 ^ j * θ))| with ha
    have hfac : ∀ j ∈ range k, ‖1 + ee (α + 2 ^ j * θ)‖ = 2 * a j := by
      intro j _
      have := norm_ee_add_ee 0 (α + 2 ^ j * θ)
      rw [ee_zero, sub_zero] at this
      exact this
    rw [prod_congr rfl hfac, prod_mul_distrib, prod_const, card_range]
    have hcz : Real.cos (Real.pi * (z / 3)) ≤ 159 / 160 := by
      have := one_sub_cos_ge (dnorm_nonneg α) hz1
      rw [← hz] at this
      nlinarith
    have hpair : ∀ j, a j ≤ 159 / 160 ∨ a (j + 1) ≤ 159 / 160 := by
      intro j
      have hp := good_of_pair (a := α) (x := α + 2 ^ j * θ) (y := α + 2 ^ (j + 1) * θ)
        (by rw [pow_succ]; ring)
      rcases hp with h | h
      · left
        exact (abs_cos_le_cos_of_dnorm (by positivity) (by rw [← hz] at h; linarith)).trans hcz
      · right
        exact (abs_cos_le_cos_of_dnorm (by positivity) (by rw [← hz] at h; linarith)).trans hcz
    have hprod := prod_pairs_le a (fun _ => abs_nonneg _) (fun _ => Real.abs_cos_le_one _) hc0
      hpair k
    have hexp : lam / (R + 5) - 2 ≤ (Q' / 2 - 1) / ((R - 1) / 2 + 3) + k / 2 := by
      have hE1 := exp_count (lam := Q') hR
      have hk2 : k / (R + 5) ≤ k / 2 := Nat.div_le_div_left (by omega) (by norm_num)
      have hadd : (Q' + k) / (R + 5) ≤ Q' / (R + 5) + k / (R + 5) + 1 := by
        rw [Nat.add_div (by omega)]; split_ifs <;> omega
      rw [show lam = Q' + k by omega]
      omega
    calc ‖∑ u ∈ range (2 ^ Q'), fA Q' N' α u * ee (-(u * t))‖ *
          ((2 : ℝ) ^ k * ∏ j ∈ range k, a j)
        ≤ (2 ^ Q' * (159 / 160) ^ ((Q' / 2 - 1) / ((R - 1) / 2 + 3))) *
            (2 ^ k * (159 / 160) ^ (k / 2)) := by
          apply mul_le_mul h1 (mul_le_mul_of_nonneg_left hprod (by positivity))
            (mul_nonneg (by positivity) (prod_nonneg (fun _ _ => abs_nonneg _))) (by positivity)
      _ = 2 ^ lam * (159 / 160) ^ ((Q' / 2 - 1) / ((R - 1) / 2 + 3) + k / 2) := by
          rw [show lam = Q' + k by omega, pow_add, pow_add]; ring
      _ ≤ 2 ^ lam * (159 / 160) ^ (lam / (R + 5) - 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc0 hc1 hexp) (by positivity)

end DigitSums

#print axioms DigitSums.lemmaAprime
