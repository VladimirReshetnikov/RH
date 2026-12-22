import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Selberg.AbelBound
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.CharPartialSums

/-!
# Weighted windows of a periodic signed row

Suppose the two parts of a periodic row have the same sum `B` over a
complete period. Every window has absolute signed sum at most `B`.
By Abel summation, weighting by a nonincreasing natural sequence `G`
bounds each window starting at `s` by `B · G(s)`. This includes the
empty window and requires no pointwise bound on the two parts.

The coefficient and the weight both read the index `s+i`. They use
separate parameters packed as `⟨⟨s, ⟨q,t⟩⟩, ⟨s,z⟩⟩`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open AbsDiff (absd absd_congr)

variable {d : Nat} {Γ : List (Fm PTm d)}

/-! ## Readings of the packed window -/

/-- The summand of a weighted window, `χ((s + i) mod q, t) · G(s + i, z)`: variable `0 = i`, variable
`1 = ⟨⟨s, ⟨q, t⟩⟩, ⟨s, z⟩⟩`. -/
abbrev tailB (χ G : PTm 2) : PTm 2 := AbelParts.agB (PairedSum.fstB (offB (perB χ))) (PairedSum.sndB (offB G))

theorem etl_inst2_tailB (χ G : PTm 2) (i w : PTm d) :
    inst2 (tailB χ G) i w = inst2 (PairedSum.fstB (offB (perB χ))) i w * inst2 (PairedSum.sndB (offB G)) i w :=
  AbelParts.inst2_agB _ _ i w

/-- The coefficient: `PairedSum.fstB (offB (perB χ)) (i, ⟨⟨s, ⟨q, t⟩⟩, B⟩) = χ((s + i) mod q, t)`. -/
theorem etl_a_at (χ : PTm 2) (i s q t B : PTm d) :
    Γ ⊢[PRAAx] inst2 (PairedSum.fstB (offB (perB χ))) i (pairT (pairT s (pairT q t)) B) ≐ inst2 χ (rem (s + i) q) t := by
  rw [PairedSum.inst2_fstB]
  exact (congrInst2 (offB (perB χ)) (.eqRefl i) (fst_pair (pairT s (pairT q t)) B)).eqTrans
    (offPer_at χ i s q t)

/-- The weight: `PairedSum.sndB (offB G) (i, ⟨A, ⟨s, z⟩⟩) = G(s + i, z)`. -/
theorem etl_g_at (G : PTm 2) (i A s z : PTm d) :
    Γ ⊢[PRAAx] inst2 (PairedSum.sndB (offB G)) i (pairT A (pairT s z)) ≐ inst2 G (s + i) z := by
  rw [PairedSum.inst2_sndB]
  exact (congrInst2 (offB G) (.eqRefl i) (snd_pair A (pairT s z))).eqTrans (offB_at G i s z)

/-- The summand: `tailB χ G (i, ⟨⟨s, ⟨q, t⟩⟩, ⟨s, z⟩⟩) = χ((s + i) mod q, t) · G(s + i, z)`. -/
theorem tailB_at (χ G : PTm 2) (i s q t z : PTm d) :
    Γ ⊢[PRAAx] inst2 (tailB χ G) i (pairT (pairT s (pairT q t)) (pairT s z)) ≐
      inst2 χ (rem (s + i) q) t * inst2 G (s + i) z := by
  rw [etl_inst2_tailB]
  exact congrMul (etl_a_at χ i s q t (pairT s z)) (etl_g_at G i (pairT s (pairT q t)) s z)

/-- The summand at offset `N+1`, with the weight first as in a series tail. -/
theorem tailB_at_succ (χ W : PTm 2) (i N q t y : PTm d) :
    Γ ⊢[PRAAx] inst2 (tailB χ W) i (pairT (pairT (succ N) (pairT q t)) (pairT (succ N) y)) ≐
      inst2 W (succ (N+i)) y * inst2 χ (rem (succ (N+i)) q) t := by
  have shift := succ_add (Γ := Γ) N i
  exact (tailB_at χ W i (succ N) q t y).eqTrans ((mul_comm _ _).eqTrans
    (congrMul (congrInst2 W shift (.eqRefl _)) (congrInst2 χ (congrAp2 remF shift (.eqRefl _)) (.eqRefl _))))

/-- The first projection removes the weight parameter from the coefficient sum. -/
theorem etl_sumA (χ : PTm 2) (N s q t B : PTm d) :
    Γ ⊢[PRAAx] ap2 (sumF (PairedSum.fstB (offB (perB χ)))) N (pairT (pairT s (pairT q t)) B) ≐
      ap2 (sumF (offB (perB χ))) N (pairT s (pairT q t)) := by
  refine sum_congr_bounded _ _ _ _ N ?_
  ipra_enter [_hi] using [subst_pairT]
  rw [PairedSum.inst2_fstB]
  exact congrInst2 (offB (perB χ)) (.eqRefl _) (fst_pair _ _)

/-! ## Shifting the hypotheses into a binder -/

theorem etl_sh_two_mul (q : PTm d) : Syn.shift (two * q : PTm d) = two * Syn.shift q := by
  simp only [Syn.shift, PTm.subst_mul, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-- The bound hypothesis of a real character, shifted under one binder. -/
theorem etl_shift_bound (χp χm : PTm 2) {q t : PTm d}
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) (succ zero))) :
    Γ.map Fm.shift ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
      le (inst2 χp (var 0) (Syn.shift (Syn.shift t)) + inst2 χm (var 0) (Syn.shift (Syn.shift t)))
        (succ zero)) := by
  have shifted := hb.shift
  simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_le, subst_lt, subst_inst2, PTm.subst_add,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.up_zero,
    Syn.subst_up_shift] at shifted
  exact shifted

/-- The mean-zero hypothesis, shifted under one binder. -/
theorem etl_shift_sums (χp χm : PTm 2) {q t : PTm d} (hm : Γ ⊢[PRAAx] ap2 (sumF χp) q t ≐ ap2 (sumF χm) q t) :
    Γ.map Fm.shift ⊢[PRAAx] ap2 (sumF χp) (Syn.shift q) (Syn.shift t) ≐ ap2 (sumF χm) (Syn.shift q) (Syn.shift t) := by
  simpa only [cps_sh_ap2] using Order.shift_eq hm

/-- An antitone weight, opened at a term `x` of the shifted context: `G(x + 1, z) ≤ G(x, z)`. -/
theorem etl_anti_at (G : PTm 2) {z : PTm d}
    (hG : Γ ⊢[PRAAx] Fm.all (le (inst2 G (succ (var 0)) (Syn.shift z)) (inst2 G (var 0) (Syn.shift z))))
    (x : PTm (d + 1)) :
    Γ.map Fm.shift ⊢[PRAAx] le (inst2 G (succ x) (Syn.shift z)) (inst2 G x (Syn.shift z)) := by
  have shifted := hG.shift
  simp only [Fm.shift, Fm.subst_all, subst_le, subst_inst2, ConciseIPRA.PTm.subst_succ,
    Syn.subst_var, Syn.up_zero, Syn.subst_up_shift] at shifted
  have h := shifted.allE x
  simp only [subst_le, subst_inst2, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at h
  exact h

/-! ## Weighted windows -/

/-- The common period count times the first weight bounds every weighted window. -/
theorem window_tail_count (χp χm G : PTm 2) {q t z : PTm d} (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hm : Γ ⊢[PRAAx] ap2 (sumF χp) q t ≐ ap2 (sumF χm) q t)
    (hG : Γ ⊢[PRAAx] Fm.all (le (inst2 G (succ (var 0)) (Syn.shift z)) (inst2 G (var 0) (Syn.shift z))))
    (s R : PTm d) :
    Γ ⊢[PRAAx] le (absd (ap2 (sumF (tailB χp G)) R (pairT (pairT s (pairT q t)) (pairT s z)))
      (ap2 (sumF (tailB χm G)) R (pairT (pairT s (pairT q t)) (pairT s z)))) (ap2 (sumF χm) q t * inst2 G s z) := by
  let Y := pairT (pairT s (pairT q t)) (pairT s z)
  have first := (etl_g_at (Γ := Γ) G zero (pairT s (pairT q t)) s z).eqTrans
    (congrInst2 G (add_zero s) (.eqRefl z))
  refine le_congr (.eqRefl _) (congrMul (.eqRefl _) first)
    (abel_bound_all (PairedSum.fstB (offB (perB χp))) (PairedSum.fstB (offB (perB χm)))
      (PairedSum.sndB (offB G)) R Y (ap2 (sumF χm) q t) ?_ ?_)
  · ipra_enter using [Y, subst_pairT]
    let A := pairT (Syn.shift s) (pairT (Syn.shift q) (Syn.shift t))
    exact le_congr
      ((etl_g_at G (succ (var 0)) A (Syn.shift s) (Syn.shift z)).eqTrans
        (congrInst2 G (add_succ _ _) (.eqRefl _))).eqSymm
      (etl_g_at G (var 0) A (Syn.shift s) (Syn.shift z)).eqSymm (etl_anti_at G hG (Syn.shift s + var 0))
  · ipra_enter with [hq, hm] using [Y, subst_pairT, subst_ap2]
    exact le_congr (absd_congr (etl_sumA χp _ _ _ _ _) (etl_sumA χm _ _ _ _ _)).eqSymm (.eqRefl _)
      (per_window_le_count χp χm (Syn.shift s) (succ (var 0)) _ _ hq hm)

/-- The evaluator bound in terms of the modulus, for every window length. -/
theorem window_tail_length (χp χm G : PTm 2) {q t z : PTm d} (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) (succ zero)))
    (hm : Γ ⊢[PRAAx] ap2 (sumF χp) q t ≐ ap2 (sumF χm) q t)
    (hG : Γ ⊢[PRAAx] Fm.all (le (inst2 G (succ (var 0)) (Syn.shift z)) (inst2 G (var 0) (Syn.shift z))))
    (s R : PTm d) :
    Γ ⊢[PRAAx] le (absd (ap2 (sumF (tailB χp G)) R (pairT (pairT s (pairT q t)) (pairT s z)))
      (ap2 (sumF (tailB χm G)) R (pairT (pairT s (pairT q t)) (pairT s z)))) (two * q * inst2 G s z) := by
  have twice (x : PTm d) : Γ ⊢[PRAAx] le x (two*x) :=
    le_congr (one_mul x) (.eqRefl _) (mul_le_mul_right x Common.one_le_two)
  exact le_trans (window_tail_count χp χm G hq hm hG s R)
    (mul_le_mul_right _ (le_trans (twice _) (le_trans (real_char_count_bound χp χm hb hm) (twice q))))

/-- The inclusive-endpoint version used for sums indexed by `i ≤ L`. -/
theorem window_tail (χp χm G : PTm 2) {q t z : PTm d} (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) (succ zero)))
    (hm : Γ ⊢[PRAAx] ap2 (sumF χp) q t ≐ ap2 (sumF χm) q t)
    (hG : Γ ⊢[PRAAx] Fm.all (le (inst2 G (succ (var 0)) (Syn.shift z)) (inst2 G (var 0) (Syn.shift z))))
    (s L : PTm d) :
    Γ ⊢[PRAAx] le (absd (ap2 (sumF (tailB χp G)) (succ L) (pairT (pairT s (pairT q t)) (pairT s z)))
      (ap2 (sumF (tailB χm G)) (succ L) (pairT (pairT s (pairT q t)) (pairT s z)))) (two * q * inst2 G s z) :=
  window_tail_length χp χm G hq hb hm hG s (succ L)

/-! ## Rearranging weighted sums -/

theorem etl_ring_uwx (u W X : PTm d) : Γ ⊢[PRAAx] (u * W) * X ≐ W * (u * X) :=
  (congrMul (mul_comm u W) (.eqRefl X)).eqTrans (mul_assoc W u X)

theorem etl_ring_a (A T B : PTm d) : Γ ⊢[PRAAx] (A + T) + B ≐ T + (A + B) :=
  cps_add_rotate A T B

theorem etl_ring_b (B T A : PTm d) : Γ ⊢[PRAAx] (B + T) + A ≐ T + (A + B) :=
  (cps_add_rotate B T A).eqTrans (congrAdd (.eqRefl T) (add_comm B A))

/-- Adding the same term to both sides keeps a distance bound: `U = A + X`, `V = B + X`, `|A − B| ≤ c` give
`|U − V| ≤ c`. -/
theorem etl_absd_cancel {U V A B X c : PTm d} (eU : Γ ⊢[PRAAx] U ≐ A + X) (eV : Γ ⊢[PRAAx] V ≐ B + X)
    (h : Γ ⊢[PRAAx] le (absd A B) c) : Γ ⊢[PRAAx] le (absd U V) c :=
  cps_absd_cancel eU eV h

#print axioms window_tail_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
