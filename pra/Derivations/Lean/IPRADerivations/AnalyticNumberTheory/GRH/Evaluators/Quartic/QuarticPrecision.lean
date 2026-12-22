import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.QuarticTail
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeightPrecision

/-!
# Fixed-truncation precision for the quartic evaluator

At a fixed cutoff `N`, refining the root weights from `K` to `K + r` bits
changes the normalized quartic evaluation by at most `N / 2^K` in the
Gaussian L1 norm. The proof charges each coefficient's rounding error
once, because the four quartic classes have total weight at most one.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (monus pred)
open LeanProofs.ConciseIPRA.Syn (var)
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (inst2_adB)
open scoped Fm

variable {k : Nat} {Γ : List (Fm PTm k)}

private def precisionData (K r a b : PTm k) : PTm k := pairT K (pairT r (pairT a b))

private def precisionRemainder : PTm 2 :=
  let K := fstT (var 1)
  let r := fstT (sndT (var 1))
  let a := fstT (sndT (sndT (var 1)))
  let b := sndT (sndT (sndT (var 1)))
  monus (rootWeight (K + r) a b (var 0)) (pw two r * rootWeight K a b (var 0))

private theorem precision_remainder_at (K r a b n : PTm k) :
    Γ ⊢[PRAAx] inst2 precisionRemainder n (precisionData K r a b) ≐
      monus (rootWeight (K + r) a b n) (pw two r * rootWeight K a b n) := by
  let y := precisionData K r a b
  have hab : Γ ⊢[PRAAx] sndT (sndT y) ≐ pairT a b := (congrSndT (snd_pair _ _)).eqTrans (snd_pair _ _)
  simp only [inst2, precisionRemainder, subst_rootWeight, subst_fstT, subst_sndT,
    PTm.subst_monus, PTm.subst_mul, PTm.subst_add, subst_ap2, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, two, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact congrMonus
    (etl_rw_congr (congrAdd (fst_pair _ _) ((congrFstT (snd_pair _ _)).eqTrans (fst_pair _ _)))
      ((congrFstT hab).eqTrans (fst_pair a b)) ((congrSndT hab).eqTrans (snd_pair a b)) (.eqRefl n))
    (congrMul (congrAp2 powF ((congrFstT (snd_pair _ _)).eqTrans (fst_pair _ _)) (.eqRefl _))
      (etl_rw_congr (fst_pair _ _) ((congrFstT hab).eqTrans (fst_pair a b))
        ((congrSndT hab).eqTrans (snd_pair a b)) (.eqRefl n)))

private theorem precision_split (K r a b n : PTm k) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] rootWeight (K + r) a b n ≐ pw two r * rootWeight K a b n +
      inst2 precisionRemainder n (precisionData K r a b) :=
  (eq_add_of_le (rw_precision_nested K r a b n hb).andE₁).eqTrans
    (congrAdd (.eqRefl _) (precision_remainder_at K r a b n).eqSymm)

private theorem precision_remainder_bound (K r a b n : PTm k) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (inst2 precisionRemainder n (precisionData K r a b)) (pred (pw two r)) :=
  Order.le_of_lt_succ (le_congr (.eqRefl _) (Common.pos_of_one_le (pw_one_le (le_succ_self one) r))
    (le_of_add_le_add_right (le_congr (succ_add _ _).eqSymm (add_comm _ _)
      (lt_congr ((precision_split K r a b n hb).eqTrans (add_comm _ _)) (mul_succ _ _)
        (rw_precision_nested K r a b n hb).andE₂))))

private theorem precision_series_at (C : PTm 2) (i p m K r a b : PTm k) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] inst2 (tabSerB rwG C) i (pairT p (pairT (pairT (K + r) (pairT a b)) m)) ≐
      pw two r * inst2 (tabSerB rwG C) i (pairT p (pairT (pairT K (pairT a b)) m)) +
      one * inst2 (tabSerB precisionRemainder C) i (pairT p (pairT (precisionData K r a b) m)) := by
  let y := pairT K (pairT a b); let Y := pairT (K + r) (pairT a b); let z := precisionData K r a b
  let u := eqb (gcd (succ i) p) one; let c := inst2 C (rem (succ i) p) m; let S := pw two r
  let w := inst2 rwG (succ i) y; let R := inst2 precisionRemainder (succ i) z
  exact (et_ser_at rwG C i p Y m).eqTrans ((congrMul (congrMul (.eqRefl u)
    ((rwG_at (K + r) a b (succ i)).eqTrans ((precision_split K r a b (succ i) hb).eqTrans
      (congrAdd (congrMul (.eqRefl S) (rwG_at K a b (succ i)).eqSymm) (.eqRefl R))))) (.eqRefl c)).eqTrans
    ((show Γ ⊢[PRAAx] (u * (S * w + R)) * c ≐ S * ((u * w) * c) + one * ((u * R) * c) by ipra_ring).eqTrans
      (congrAdd (congrMul (.eqRefl S) (et_ser_at rwG C i p y m).eqSymm)
        (congrMul (.eqRefl one) (et_ser_at precisionRemainder C i p z m).eqSymm))))

private theorem precision_shift_scale (r : PTm k) : Syn.shift (pw two r) = pw two (Syn.shift r) := by
  simp only [Syn.shift, pw, subst_ap2, two, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem precision_series_split (j : Fin 4) (N p m K r a b : PTm k)
    (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] quarticSeriesSum rwG p m (pairT (K + r) (pairT a b)) N j ≐
      pw two r * quarticSeriesSum rwG p m (pairT K (pairT a b)) N j +
      quarticSeriesSum precisionRemainder p m (precisionData K r a b) N j := by
  refine (gev_sum_scale2 (Γ := Γ) (tabSerB rwG (quarticClass j)) (tabSerB rwG (quarticClass j))
      (tabSerB precisionRemainder (quarticClass j)) (N := N)
      (z := pairT p (pairT (pairT (K + r) (pairT a b)) m))
      (K1 := pw two r) (x1 := pairT p (pairT (pairT K (pairT a b)) m))
      (K2 := one) (x2 := pairT p (pairT (precisionData K r a b) m)) (.allI (.impI ?_))).eqTrans
    (congrAdd (.eqRefl _) (one_mul _))
  simp only [precisionData, shift_pairT, precision_shift_scale, ga_sh_one]
  rw [show Syn.shift (K + r) = Syn.shift K + Syn.shift r by simp only [Syn.shift, PTm.subst_add]]
  exact precision_series_at (quarticClass j) (var 0) (Syn.shift p) (Syn.shift m) (Syn.shift K)
    (Syn.shift r) (Syn.shift a) (Syn.shift b) (Order.shift_one_le hb).wk

private theorem precision_table_split (j : Fin 4) (N p m K r a b : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] quarticTableValues rwG p m (pairT (K + r) (pairT a b)) N j ≐
      pw two r * quarticTableValues rwG p m (pairT K (pairT a b)) N j +
      quarticTableValues precisionRemainder p m (precisionData K r a b) N j :=
  (tab_eval_pos rwG (quarticClass j) (quarticClass (j + 2)) hp).eqTrans
    ((precision_series_split j N p m K r a b hb).eqTrans
      (congrAdd (congrMul (.eqRefl _) (tab_eval_pos rwG (quarticClass j) (quarticClass (j + 2)) hp).eqSymm)
        (tab_eval_pos precisionRemainder (quarticClass j) (quarticClass (j + 2)) hp).eqSymm))

private theorem precision_mass_bound (N p K r a b : PTm k) (hp : Γ ⊢[PRAAx] le one p)
    (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (gaNorm (tabB precisionRemainder) (zero : PTm 2) p
      (tabPar N p (precisionData K r a b))) (N * pred (pw two r)) := by
  let z := precisionData K r a b
  have er : Γ ⊢[PRAAx] gaNorm (tabB precisionRemainder) (zero : PTm 2) p (tabPar N p z) ≐
      ap2 (sumF (tabMassB precisionRemainder)) N (pairT p z) := by
    refine (sum_congr_bounded _ _ _ _ p (.allI (.impI ?_))).eqTrans (tab_mass precisionRemainder hp)
    rw [inst2_adB, gev_inst2_zero]; exact ga_absd_zero _
  refine le_congr er.eqSymm (.eqRefl _) (sum_le_uniform_bound (tabMassB precisionRemainder) (.allI (.impI ?_)))
  simp only [z, precisionData, shift_pairT]
  rw [show Syn.shift (pred (pw two r)) = pred (Syn.shift (pw two r)) from PTm.subst_pred _ _, precision_shift_scale]
  exact le_congr (et_mass_at precisionRemainder (var 0) (Syn.shift p) _).eqSymm (.eqRefl _)
    (le_trans (le_congr (.eqRefl _) (one_mul _) (mul_le_mul_right _ (Common.eqb_le_one _ _)))
      (precision_remainder_bound (Syn.shift K) (Syn.shift r) (Syn.shift a) (Syn.shift b)
        (succ (var 0)) (Order.shift_one_le hb)).wk)

/-- At a fixed cutoff the total scaled Gaussian discrepancy is bounded by `N · (2^r − 1)`. -/
theorem quartic_eval_precision {p m : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hpm : Γ ⊢[PRAAx] p ≐ qchP m) (N K r a b : PTm k) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (quarticDist (quarticTableValues rwG p m (pairT (K + r) (pairT a b)) N)
      (fun j => pw two r * quarticTableValues rwG p m (pairT K (pairT a b)) N j))
      (N * pred (pw two r)) := by
  have hpos := Common.one_le_of_pos (prime_eq_succ_pred hp)
  have split (j : Fin 4) := precision_table_split j N p m K r a b hpos hb
  exact le_congr (congrAdd (cps_absd_cut (split 0) (split 2)) (cps_absd_cut (split 1) (split 3))).eqSymm
    (.eqRefl _) (le_trans (gauss_eval_le_norm (tabB precisionRemainder) (zero : PTm 2)
      quartC0 quartC1 quartC2 quartC3 (u := tabPar N p (precisionData K r a b)) (quart_bound hp hpm))
      (precision_mass_bound N p K r a b hpos hb))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
