import Mathlib
import DigitSums.H1A.Descent
import DigitSums.H1A.GapLowWeight
/-!
# Section 2 descent routed through the faithful gap node (Q9117, Target A)

`H1Descent` needs the gap estimate only for terminal end masks of weight `≤ Wterm(d) · B`
(invariant of `hdescent_stage`), and its three large-`n` lemmas carry that weight premise.
This file instantiates them with the effective low-weight node `H1AGapLW.prop_gap_lowWeight_eff`
(collar `a` independent of `K`, computable `K ↦ (c, C)`, with `K = Wterm(d)`), and rebuilds the
computable scale `k(d)` with `d`-dependent gap constants (`computable_descentK_lw`).
-/

namespace H1DescentLW

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40cWalsh H1Descent
open scoped BigOperators Classical

noncomputable section

lemma computable_descentK_lw {K_box W_samp K_samp : ℕ → ℕ}
    (hKb : Computable K_box) (hWs : Computable W_samp) (hKs : Computable K_samp)
    (A_gap : ℕ) {Cn cInv : ℕ → ℕ} (hCn : Computable Cn) (hcInv : Computable cInv) :
    Computable (fun d => descentK K_box W_samp K_samp A_gap
      (Cn (blockCountBound W_samp A_gap d * threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 1) (cInv (blockCountBound W_samp A_gap d * threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 1) d) := by
  -- Every helper (`collarRecip`, `maxWidthRecip`, `blockCountBound`, `samplerS`,
  -- `totalTests`, `boxScaleBound`, `sampScaleBound`, `massBudget`, `threshMult`)
  -- is built from `K_box`, `W_samp`, `K_samp` by primitive recursion, `Nat.pair`,
  -- `+`, `*`, `^`, `max`, and bounded `Finset.fold max` (bounded recursion).
  have hcomp_max : Computable₂ (max : ℕ → ℕ → ℕ) := by
    have : (fun p : ℕ × ℕ => max p.1 p.2) = fun p => if p.1 ≤ p.2 then p.2 else p.1 := by
      ext ⟨a, b⟩; simp [max_def]
    exact Primrec₂.to_comp (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd)
      Primrec.snd Primrec.fst)
  have hcomp_fold : ∀ {f : ℕ → ℕ → ℕ}, Computable₂ f → ∀ {g : ℕ → ℕ}, Computable g →
      Computable (fun d => (range (g d)).fold max 1 (fun i => f d i)) := by
    intro f hf g hg
    -- Define `F (d, k) = (range k).fold max 1 (f d)` by recursion on `k`
    have hrec : Computable (fun p : ℕ × ℕ => (range p.2).fold max 1 (fun i => f p.1 i)) := by
      have hstep : ∀ d k, (range (k + 1)).fold max 1 (fun i => f d i) =
          max (f d k) ((range k).fold max 1 (fun i => f d i)) := by
        intro d k; rw [Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self]
      have hbase : ∀ d, (range 0).fold max 1 (fun i => f d i) = 1 := fun _ => rfl
      refine (Computable.nat_rec (α := ℕ × ℕ) (σ := ℕ) (f := fun p => p.2) (g := fun _ => 1)
        (h := fun p q => max (f p.1 q.1) q.2) Computable.snd (Computable.const 1) ?_).of_eq ?_
      · exact (hcomp_max.comp
            (hf.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
            (Computable.snd.comp Computable.snd)).to₂
      · rintro ⟨d, k⟩
        induction k with
        | zero => simp [hbase]
        | succ k ih => dsimp only at *; rw [hstep, ih]
    exact hrec.comp (Computable.id.pair hg)
  have hcol : Computable₂ (collarRecip W_samp A_gap) := by
    refine (Computable.nat_rec (α := ℕ × ℕ) (σ := ℕ) (f := fun p => p.2)
      (g := fun _ => max 10 (2 * A_gap + 1))
      (h := fun p q => 4 * max (W_samp (Nat.pair (max p.1 2) (2 * q.2)) + 1) q.2 + 1)
      Computable.snd (Computable.const _) ?_).to₂.of_eq ?_
    · have hD : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => max p.1.1 2) :=
        hcomp_max.comp (Computable.fst.comp Computable.fst) (Computable.const 2)
      have hprev : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) :=
        Computable.snd.comp Computable.snd
      have hwi : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
          W_samp (Nat.pair (max p.1.1 2) (2 * p.2.2)) + 1) :=
        (Primrec.succ.to_comp).comp (hWs.comp (Primrec₂.natPair.to_comp.comp hD
          ((Primrec.nat_mul.to_comp).comp (Computable.const 2) hprev)))
      exact ((Primrec.succ.to_comp).comp ((Primrec.nat_mul.to_comp).comp (Computable.const 4)
        (hcomp_max.comp hwi hprev))).to₂
    · rintro ⟨d, i⟩
      induction i with
      | zero => rfl
      | succ i ih => rw [collarRecip]; dsimp only at *; rw [ih]
  have hmwr : Computable (maxWidthRecip W_samp A_gap) := by
    apply hcomp_fold _ Computable.id
    have hD : Computable (fun p : ℕ × ℕ => max p.1 2) :=
      hcomp_max.comp Computable.fst (Computable.const 2)
    have h2c : Computable (fun p : ℕ × ℕ => 2 * collarRecip W_samp A_gap p.1 p.2) :=
      (Primrec.nat_mul.to_comp).comp (Computable.const 2) hcol
    exact (Primrec.succ.to_comp).comp (hWs.comp (Primrec₂.natPair.to_comp.comp hD h2c))
  have hb : Computable (blockCountBound W_samp A_gap) :=
    (Primrec.nat_add.to_comp).comp
      ((Primrec.nat_add.to_comp).comp hmwr
        ((Primrec.nat_mul.to_comp).comp (Computable.const 2) Computable.id))
      (Computable.const 8)
  have hpow2 : Computable (fun n : ℕ => 2 ^ n) :=
    ((Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp).comp (Computable.const 2) Computable.id
  have hS : Computable (samplerS W_samp A_gap) :=
    hpow2.comp ((Primrec.succ.to_comp).comp hb)
  have hTtot : Computable (totalTests W_samp A_gap) :=
    (Primrec.nat_mul.to_comp).comp
      ((Primrec.nat_mul.to_comp).comp
        ((Primrec.succ.to_comp).comp Computable.id)
        ((Primrec.nat_add.to_comp).comp Computable.id (Computable.const 2)))
      (hpow2.comp hb)
  have hMbox : Computable (boxScaleBound K_box W_samp A_gap) := by
    have hsmax : Computable (fun d => samplerS W_samp A_gap d + 2 * max d 2) :=
      (Primrec.nat_add.to_comp).comp hS
        ((Primrec.nat_mul.to_comp).comp (Computable.const 2)
          (hcomp_max.comp Computable.id (Computable.const 2)))
    have hwb : Computable walshB :=
      (Primrec.nat_add.to_comp).comp
        ((Primrec.nat_mul.to_comp).comp (Computable.const 2) Computable.id)
        (Computable.const 5)
    have hwinv : Computable (fun d =>
        2 * walshB (samplerS W_samp A_gap d + 2 * max d 2) *
          2 ^ (walshB (samplerS W_samp A_gap d + 2 * max d 2) *
            (samplerS W_samp A_gap d + 2 * max d 2 + 1) +
            (samplerS W_samp A_gap d + 2 * max d 2))) := by
      have hwbs := hwb.comp hsmax
      exact (Primrec.nat_mul.to_comp).comp
        ((Primrec.nat_mul.to_comp).comp (Computable.const 2) hwbs)
        (hpow2.comp ((Primrec.nat_add.to_comp).comp
          ((Primrec.nat_mul.to_comp).comp hwbs ((Primrec.succ.to_comp).comp hsmax))
          hsmax))
    have hinner : Computable₂ (fun d j =>
        (range (d + 1)).fold max 1 (fun t =>
          K_box (Nat.pair j (Nat.pair t (samplerS W_samp A_gap d + 2 * max d 2))) + 1)) := by
      have hf : Computable₂ (fun p : ℕ × ℕ => fun t : ℕ =>
          K_box (Nat.pair p.2 (Nat.pair t (samplerS W_samp A_gap p.1 + 2 * max p.1 2))) + 1) := by
        have h1 : Computable (fun q : (ℕ × ℕ) × ℕ => q.1.2) :=
          Computable.snd.comp Computable.fst
        have h2 : Computable (fun q : (ℕ × ℕ) × ℕ => q.2) := Computable.snd
        have h3 : Computable (fun q : (ℕ × ℕ) × ℕ =>
            samplerS W_samp A_gap q.1.1 + 2 * max q.1.1 2) :=
          hsmax.comp (Computable.fst.comp Computable.fst)
        exact (Primrec.succ.to_comp).comp (hKb.comp (Primrec₂.natPair.to_comp.comp h1
          (Primrec₂.natPair.to_comp.comp h2 h3)))
      have hg : Computable (fun p : ℕ × ℕ => p.1 + 1) :=
        (Primrec.succ.to_comp).comp Computable.fst
      -- Apply bounded fold on `ℕ × ℕ`
      have hrec : Computable (fun p : (ℕ × ℕ) × ℕ =>
          (range p.2).fold max 1 (fun t =>
            K_box (Nat.pair p.1.2 (Nat.pair t (samplerS W_samp A_gap p.1.1 + 2 * max p.1.1 2))) + 1)) := by
        refine (Computable.nat_rec (α := (ℕ × ℕ) × ℕ) (σ := ℕ) (f := fun q => q.2) (g := fun _ => 1)
          (h := fun p r => max (K_box (Nat.pair p.1.2 (Nat.pair r.1 (samplerS W_samp A_gap p.1.1 + 2 * max p.1.1 2))) + 1) r.2)
          Computable.snd (Computable.const 1) ?_).of_eq ?_
        · exact (hcomp_max.comp
            (hf.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
            (Computable.snd.comp Computable.snd)).to₂
        · rintro ⟨⟨d, j⟩, k⟩
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self]
            dsimp only at *; rw [ih]
      exact (hrec.comp (Computable.id.pair hg)).to₂
    have houter : Computable (fun d =>
        (range (d + 1)).fold max 1 (fun j =>
          (range (d + 1)).fold max 1 (fun t =>
            K_box (Nat.pair j (Nat.pair t (samplerS W_samp A_gap d + 2 * max d 2))) + 1))) :=
      hcomp_fold hinner ((Primrec.succ.to_comp).comp Computable.id)
    exact hcomp_max.comp (hcomp_max.comp houter hwinv) (Computable.const 4)
  have hMsamp : Computable (sampScaleBound W_samp K_samp A_gap) := by
    apply hcomp_fold _ Computable.id
    have hD : Computable (fun p : ℕ × ℕ => max p.1 2) :=
      hcomp_max.comp Computable.fst (Computable.const 2)
    have h2c : Computable (fun p : ℕ × ℕ => 2 * collarRecip W_samp A_gap p.1 p.2) :=
      (Primrec.nat_mul.to_comp).comp (Computable.const 2) hcol
    have hb1 : Computable (fun p : ℕ × ℕ => blockCountBound W_samp A_gap p.1) :=
      hb.comp Computable.fst
    have hS1 : Computable (fun p : ℕ × ℕ => samplerS W_samp A_gap p.1) :=
      hS.comp Computable.fst
    exact (Primrec.succ.to_comp).comp (hKs.comp
      (Primrec₂.natPair.to_comp.comp hD
        (Primrec₂.natPair.to_comp.comp h2c
          (Primrec₂.natPair.to_comp.comp hb1 hS1))))
  have hmassB : Computable₂ massBudget := by
    refine (Computable.nat_rec (α := ℕ × ℕ) (σ := ℕ) (f := fun p => p.2) (g := fun _ => 0)
      (h := fun p q => q.2 + (2 * p.1 * (q.2 + 4) + 1))
      Computable.snd (Computable.const 0) ?_).to₂.of_eq ?_
    · have hM : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) := Computable.fst.comp Computable.fst
      have hm : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) := Computable.snd.comp Computable.snd
      exact ((Primrec.nat_add.to_comp).comp hm
        ((Primrec.succ.to_comp).comp ((Primrec.nat_mul.to_comp).comp
          ((Primrec.nat_mul.to_comp).comp (Computable.const 2) hM)
          ((Primrec.nat_add.to_comp).comp hm (Computable.const 4))))).to₂
    · rintro ⟨M, i⟩
      induction i with
      | zero => rfl
      | succ i ih => rw [massBudget]; dsimp only at *; rw [ih]
  have hthresh : Computable₂ threshMult := by
    have h1 : Computable (fun p : ℕ × ℕ => massBudget p.1 p.2) := hmassB
    exact (Primrec.succ.to_comp).comp ((Primrec.nat_mul.to_comp).comp
      ((Primrec.nat_mul.to_comp).comp (Computable.const 2) Computable.fst)
      ((Primrec.nat_add.to_comp).comp h1 (Computable.const 4)))
  -- Compose the final arithmetic formula of `descentK`
  have hAd1 : Computable (fun d => collarRecip W_samp A_gap d d) :=
    hcol.comp Computable.id Computable.id
  have hMterm : Computable (fun d => massBudget (boxScaleBound K_box W_samp A_gap d)
      (totalTests W_samp A_gap d)) :=
    hmassB.comp hMbox hTtot
  have hWterm : Computable (fun d => blockCountBound W_samp A_gap d *
      threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) :=
    (Primrec.nat_mul.to_comp).comp hb (hthresh.comp hMbox hTtot)
  have hC' : Computable (fun d => Cn (blockCountBound W_samp A_gap d * threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 1) :=
    (Primrec.succ.to_comp).comp (hCn.comp hWterm)
  have hc' : Computable (fun d => cInv (blockCountBound W_samp A_gap d * threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 1) :=
    (Primrec.succ.to_comp).comp (hcInv.comp hWterm)
  have hCmid : Computable (fun d => massBudget (boxScaleBound K_box W_samp A_gap d)
      (totalTests W_samp A_gap d) + 4 * (blockCountBound W_samp A_gap d *
      threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 8) :=
    (Primrec.nat_add.to_comp).comp
      ((Primrec.nat_add.to_comp).comp hMterm
        ((Primrec.nat_mul.to_comp).comp (Computable.const 4) hWterm))
      (Computable.const 8)
  have hEeta : Computable (fun d => 4 * (cInv (blockCountBound W_samp A_gap d * threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 1) *
      (massBudget (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d) +
        4 * (blockCountBound W_samp A_gap d *
          threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 8 + 1) + 4) :=
    (Primrec.nat_add.to_comp).comp
      ((Primrec.nat_mul.to_comp).comp ((Primrec.nat_mul.to_comp).comp (Computable.const 4) hc')
        ((Primrec.succ.to_comp).comp hCmid))
      (Computable.const 4)
  have hBase : Computable (fun d => descentBase K_box W_samp K_samp A_gap
      (Cn (blockCountBound W_samp A_gap d * threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 1) (cInv (blockCountBound W_samp A_gap d * threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 1) d) := by
    unfold descentBase
    have hsum : Computable (fun d =>
        collarRecip W_samp A_gap d d + sampScaleBound W_samp K_samp A_gap d +
          totalTests W_samp A_gap d + boxScaleBound K_box W_samp A_gap d +
          massBudget (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d) +
          (Cn (blockCountBound W_samp A_gap d * threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 1) + (cInv (blockCountBound W_samp A_gap d * threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 1) + 16) :=
      (Primrec.nat_add.to_comp).comp
        ((Primrec.nat_add.to_comp).comp
          ((Primrec.nat_add.to_comp).comp
            ((Primrec.nat_add.to_comp).comp
              ((Primrec.nat_add.to_comp).comp
                ((Primrec.nat_add.to_comp).comp
                  ((Primrec.nat_add.to_comp).comp hAd1 hMsamp) hTtot) hMbox)
              hMterm)
            hC')
          hc')
        (Computable.const 16)
    exact (Primrec.nat_mul.to_comp).comp
      ((Primrec.nat_mul.to_comp).comp (Computable.const (2 ^ 18)) hEeta) hsum
  have hN0 : Computable (fun d => descentN0 K_box W_samp K_samp A_gap
      (Cn (blockCountBound W_samp A_gap d * threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 1) (cInv (blockCountBound W_samp A_gap d * threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 1) d) := by
    unfold descentN0
    exact ((Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp).comp hBase (Computable.const 16)
  unfold descentK
  exact hcomp_max.comp
    ((Primrec.nat_add.to_comp).comp
      ((Primrec.nat_mul.to_comp).comp (Computable.const 8) hAd1)
      (Computable.const 2))
    (hcomp_max.comp
      ((Primrec.nat_add.to_comp).comp
        ((Primrec.nat_add.to_comp).comp
          ((Primrec.nat_mul.to_comp).comp
            ((Primrec.nat_mul.to_comp).comp (Computable.const 8) hEeta)
            hc')
          ((Primrec.nat_mul.to_comp).comp (Computable.const 8) hC'))
        (Computable.const 32))
      ((Primrec.nat_mul.to_comp).comp (Computable.const 8) hN0))

/-- `independentPrefixes` from the faithful (effective, low-weight) gap node. -/
theorem independentPrefixes_of_estimates_lw
    (hbox : DigitSums.H1A.InternalSpecs.prop_box)
    (hsamp : DigitSums.H1A.InternalSpecs.prop_sampler)
    (hgap : H1AGapLW.prop_gap_lowWeight_eff)
    (hmass : DigitSums.H1A.InternalSpecs.lem_mass) :
    D40Bridge.independentPrefixes := by
  obtain ⟨K_box, hKb_comp, hbox_spec⟩ := hbox
  obtain ⟨W_samp, K_samp, hWs_comp, hKs_comp, hsamp_spec⟩ := hsamp
  obtain ⟨a_gap, ha_gap, cInv, Cn, hcInv, hCn, hgap_spec⟩ := hgap
  obtain ⟨A_gap, hAg⟩ := exists_nat_ge ((2 : ℝ) / a_gap)
  let k : ℕ → ℕ := fun d => descentK K_box W_samp K_samp A_gap
    (Cn (blockCountBound W_samp A_gap d * threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 1) (cInv (blockCountBound W_samp A_gap d * threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 1) d
  refine ⟨k, computable_descentK_lw hKb_comp hWs_comp hKs_comp A_gap hCn hcInv, ?_⟩
  intro d hd n hn P T hP
  set K : ℕ := (blockCountBound W_samp A_gap d * threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) with hK
  have hcpos : (0 : ℝ) < 1 / ((cInv K : ℝ) + 1) := by positivity
  have hCpos : (0 : ℝ) < (Cn K : ℝ) + 1 := by positivity
  set N0 := descentN0 K_box W_samp K_samp A_gap (Cn K + 1) (cInv K + 1) d
  by_cases hn_big : 2 * N0 ≤ n
  · exact independent_prefixes_large_n (Kw := (K : ℝ)) (C_gap_nat := Cn K + 1) (c_gap_inv := cInv K + 1)
      hbox_spec hsamp_spec ha_gap hcpos hCpos
      (fun n hn l hl h2l sc mask hsc hmask hwt L U j hL hLU hU =>
        le_of_le_of_eq (hgap_spec K n hn l hl h2l sc mask hsc hmask hwt L U j hL hLU hU)
          (by rw [show -(gapY n / ((cInv K : ℝ) + 1)) = -(1 / ((cInv K : ℝ) + 1)) * gapY n by ring]))
      hmass hAg (by push_cast; exact le_rfl) (by rw [one_div_one_div]; push_cast; exact le_rfl)
      d hd le_rfl n hn_big P T hP
  · -- Small-`n` regime (`1 ≤ n < 2 * N0`): `trivial_cellSum_bound` (`≤ n + 2`)
    -- together with `Z n ≤ 4 * n < 8 * N0 < scale (k d)`, so `exp(-Z n / scale (k d)) ≥ exp(-1) ≥ 1 / 3`,
    -- and `scale (k d) / 3 ≥ (8 * N0 + 1) / 3 ≥ 2 * N0 + 2 ≥ n + 2`.
    push_neg at hn_big
    have htriv := trivial_cellSum_bound (width n (k d)) P T
    have hR_ge : 2 ^ 18 ≤ descentBase K_box W_samp K_samp A_gap (Cn K + 1) (cInv K + 1) d := by
      unfold descentBase
      have h1 : 1 ≤ 4 * (cInv K + 1) * (massBudget (boxScaleBound K_box W_samp A_gap d)
          (totalTests W_samp A_gap d) + 4 * (blockCountBound W_samp A_gap d *
          threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 8 + 1) + 4 := by omega
      have h2 : 1 ≤ collarRecip W_samp A_gap d d + sampScaleBound W_samp K_samp A_gap d +
          totalTests W_samp A_gap d + boxScaleBound K_box W_samp A_gap d +
          massBudget (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d) +
          (Cn K + 1) + (cInv K + 1) + 16 := by omega
      calc 2 ^ 18 = 2 ^ 18 * 1 * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    have hN0_ge : 2 ^ 18 ≤ N0 := le_trans hR_ge (Nat.le_self_pow (by norm_num) _)
    have hk_ge : 8 * N0 ≤ k d := le_trans (le_max_right _ _) (le_max_right _ _)
    have hsc_ge : 8 * (N0 : ℝ) + 1 ≤ scale (k d) := by
      unfold scale; exact_mod_cast (show 8 * N0 + 1 ≤ k d + 1 by omega)
    have hZ_le_4n : Z n ≤ 4 * (n : ℝ) := by
      unfold Z
      have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * (n : ℝ)) := by
        have h1 : Real.log 2 ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
        linarith [Real.log_two_gt_d9]
      have hden : (1 / 4 : ℝ) ≤ Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) := by
        have h1 : (1 / 2 : ℝ) ^ (7 / 4 : ℝ) ≤ Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hlog_ge (by norm_num)
        have h2 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (7 / 4 : ℝ) := by
          have : (1 / 2 : ℝ) ^ (2 : ℝ) ≤ (1 / 2 : ℝ) ^ (7 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
          calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
            _ ≤ (1 / 2 : ℝ) ^ (7 / 4 : ℝ) := this
        linarith
      have hnum : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) := by
        calc (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      calc (n : ℝ) ^ (1 / 4 : ℝ) / Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ)
          ≤ (n : ℝ) / (1 / 4 : ℝ) := div_le_div₀ (by linarith) hnum (by norm_num) hden
        _ = 4 * (n : ℝ) := by ring
    have hZ_div_le1 : Z n / scale (k d) ≤ 1 := by
      rw [div_le_one (by unfold scale; positivity)]
      have hn_lt : (n : ℝ) ≤ 2 * (N0 : ℝ) := by exact_mod_cast (le_of_lt hn_big)
      linarith
    have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-(Z n / scale (k d))) := by
      have h1 : Real.exp (-1) ≤ Real.exp (-(Z n / scale (k d))) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      linarith
    have hn_le_N0 : (n : ℝ) + 2 ≤ scale (k d) * (1 / 3 : ℝ) := by
      have hn_lt : (n : ℝ) ≤ 2 * (N0 : ℝ) := by exact_mod_cast (le_of_lt hn_big)
      have hN0' : (2 ^ 18 : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hN0_ge
      linarith
    calc ∑ z ∈ cells n (width n (k d)), ‖cellSum (width n (k d)) z (P z) 0 (T z)‖
        ≤ (n : ℝ) + 2 := htriv
      _ ≤ scale (k d) * (1 / 3 : ℝ) := hn_le_N0
      _ ≤ scale (k d) * Real.exp (-(Z n / scale (k d))) :=
          mul_le_mul_of_nonneg_left hexp_ge (by unfold scale; positivity)

/-- **`thm:main` from the faithful nodes**: the `W = Λ` sampler branch and the effective low-weight
gap node. -/
theorem thm_main_of_estimates_lw
    (hbox : DigitSums.H1A.InternalSpecs.prop_box)
    (hsamp : DigitSums.H1A.InternalSpecs.prop_sampler)
    (hgap : H1AGapLW.prop_gap_lowWeight_eff)
    (hmass : DigitSums.H1A.InternalSpecs.lem_mass) :
    DigitSums.H1A.Spec.thm_main :=
  D40Bridge.thm_main_part_prefix (independentPrefixes_of_estimates_lw hbox hsamp hgap hmass)

end

end H1DescentLW

#print axioms H1DescentLW.thm_main_of_estimates_lw
