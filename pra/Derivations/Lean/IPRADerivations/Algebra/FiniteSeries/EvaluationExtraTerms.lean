import IPRADerivations.Algebra.FiniteSeries.EvaluationLength
import IPRADerivations.Algebra.FiniteSeries.SumNormalization

/-! # Terms of high degree do not change the low entries of an evaluation

If a jet `Z` has no constant term, `Z^k` vanishes below index `k`. So in a
Taylor sum `Σ_{k<m} c_k Z^k` the terms with `k > j` do not contribute to the
entries of index at most `j`: the sum with `m + 1` terms and the sum with
`m + 1 + t` terms agree through `j` whenever `j ≤ m` (`taylor_at_more`).

For evaluations: `E(Z)` computed with degree bound `d` and with degree bound
`d + t` agree through `j ≤ d` (`eval_jet_more`). With `EvaluationLength` this
restricts an evaluation to a shorter length and a smaller degree bound at once
(`eval_jet_shorter`). The packet enters only through `1 ≤ q`. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough subst_sameThrough same_through_at)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def agreeUnder (A B N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))
omit [Coefficients] in
ipra_subst agreeUnder [subst_entry,Syn.subst_shift,Syn.shift_subst]

omit [Coefficients] in
private theorem through_of_under {A B j : PTm n}
    (h : Γ ⊢[PRAAx] agreeUnder A B (succ j)) :
    Γ ⊢[PRAAx] sameThrough A B j := by
  unfold sameThrough
  ipra_enter [hi]
  exact h.allOpen.wk.impE (Common.lt_succ_of_le hi)

omit [Coefficients] in
private theorem under_at {A B N i : PTm n} (h : Γ ⊢[PRAAx] agreeUnder A B N)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] entry A i ≐ entry B i := by
  ipra_elim h at i with [hi] using [agreeUnder,subst_entry]

/-- Congruence of a Taylor sum in the number of terms. -/
theorem taylor_count_congr (f : PTm 2) (q F R S N A H : PTm n) {a b : PTm n}
    (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] taylorAt f q F R S N a A H ≐ taylorAt f q F R S N b A H := by
  ipra_rw [h] using [subst_taylorAt]

variable [CoordinateCoefficients]

/-- The entries of a Taylor sum with at least one term are reduced vectors. -/
private theorem first_entry_reduced (f : PTm 2) (q F R S N m Z H i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (live : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] coeffScale q F one (entry (taylorAt f q F R S N (succ m) Z H) i) ≐
      entry (taylorAt f q F R S N (succ m) Z H) i := by
  have first := (entry_congr (taylor_at_succ f q F R S N m Z H) (.eqRefl i)).eqTrans
    (jet_add_at q F N _ _ i live)
  exact (scalar_right_congr q F one first).eqTrans
    ((coeff_add_reduced_any q F _ _ hq).eqTrans first.eqSymm)

omit [CoordinateCoefficients] in
/-- For `Z` without constant term, the term of degree `k` vanishes at every index below `k`. -/
private theorem extra_term_zero (f : PTm 2) (q F R S N k Z H i : PTm n)
    (hZ : Γ ⊢[PRAAx] jetVanish q F N Z one)
    (live : Γ ⊢[PRAAx] lt i N) (low : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] entry (jetAct q F R S N (inst2 f k H) (jetPower q F R S N Z k)) i ≐ coeffZero q F :=
  (jet_act_at q F R S N _ _ i live).eqTrans
    ((mul_pair_congr q F R S (.eqRefl _)
      (jet_vanish_at q F N _ (one * k) i (jet_vanish_power q F R S N Z one k hZ) live
        (lt_congr (.eqRefl i) (one_mul k).eqSymm low))).eqTrans (empty_product q F R S _))

omit [CoordinateCoefficients] in
/-- Adding the term of degree `k` does not change a reduced entry of index below `k`. -/
private theorem add_term (f : PTm 2) (q F R S N k Z H i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hZ : Γ ⊢[PRAAx] jetVanish q F N Z one)
    (live : Γ ⊢[PRAAx] lt i N) (low : Γ ⊢[PRAAx] lt i k)
    (red : Γ ⊢[PRAAx] coeffScale q F one (entry (taylorAt f q F R S N k Z H) i) ≐
      entry (taylorAt f q F R S N k Z H) i) :
    Γ ⊢[PRAAx] entry (taylorAt f q F R S N (succ k) Z H) i ≐ entry (taylorAt f q F R S N k Z H) i :=
  (entry_congr (taylor_at_succ f q F R S N k Z H) (.eqRefl i)).eqTrans
    ((jet_add_at q F N _ _ i live).eqTrans
      ((sum_congr q F (.eqRefl _) (extra_term_zero f q F R S N k Z H i hZ live low)).eqTrans
        (coeff_add_zero_of_red q F _ hq red)))

private theorem more_succ (f : PTm 2) (q F R S N m t Z H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hZ : Γ ⊢[PRAAx] jetVanish q F N Z one)
    (hN : Γ ⊢[PRAAx] lt j N) (hjm : Γ ⊢[PRAAx] le j m)
    (ih : Γ ⊢[PRAAx] agreeUnder (taylorAt f q F R S N (succ m) Z H)
      (taylorAt f q F R S N (succ m + t) Z H) (succ j)) :
    Γ ⊢[PRAAx] agreeUnder (taylorAt f q F R S N (succ m) Z H)
      (taylorAt f q F R S N (succ m + succ t) Z H) (succ j) := by
  unfold agreeUnder
  ipra_enter [hi] with [hq,hZ,hN,hjm,ih] using [subst_agreeUnder,subst_taylorAt,subst_jetVanish]
  have bound := Common.le_of_lt_succ hi
  have live := lt_of_le_of_lt bound hN
  have ihi := under_at ih hi
  have red := (scalar_right_congr _ _ one ihi.eqSymm).eqTrans
    ((first_entry_reduced f _ _ _ _ _ _ _ _ _ hq live).eqTrans ihi)
  refine ihi.eqTrans (Prf.eqSymm ?_)
  refine (entry_congr (taylor_count_congr f _ _ _ _ _ _ _ (add_succ _ _)) (.eqRefl _)).eqTrans ?_
  exact add_term f _ _ _ _ _ _ _ _ _ hq hZ live
    (lt_of_le_of_lt (le_trans bound hjm) (lt_of_lt_of_le (Common.lt_succ_of_le (le_refl _)) (le_add_right _ _))) red

/-- For `Z` without constant term, the Taylor sums with `m + 1` and with `m + 1 + t` terms agree
through `j ≤ m`. -/
theorem taylor_at_more (f : PTm 2) (q F R S N m t Z H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hZ : Γ ⊢[PRAAx] jetVanish q F N Z one)
    (hN : Γ ⊢[PRAAx] lt j N) (hjm : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] sameThrough (taylorAt f q F R S N (succ m) Z H)
      (taylorAt f q F R S N (succ m + t) Z H) j := by
  apply through_of_under
  ipra_binduct t using [subst_agreeUnder,subst_taylorAt]
  · unfold agreeUnder
    ipra_enter [_hi] using [subst_taylorAt]
    exact entry_congr (taylor_count_congr f _ _ _ _ _ _ _ (add_zero _)).eqSymm (.eqRefl _)
  · ipra_step [ih] with [hq,hZ,hN,hjm] using [subst_agreeUnder,subst_taylorAt,subst_jetVanish]
    exact more_succ f _ _ _ _ _ _ _ _ _ _ hq hZ hN hjm ih

/-- For `Z` without constant term, `E(Z)` with degree bounds `d` and `d + t` agree through `j ≤ d`. -/
theorem eval_jet_more (q F R S d t N Z E j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hZ : Γ ⊢[PRAAx] jetVanish q F N Z one)
    (hN : Γ ⊢[PRAAx] lt j N) (hjd : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] sameThrough (evalJet q F R S d N Z E) (evalJet q F R S (d + t) N Z E) j := by
  have main := taylor_at_more jetEntry q F R S N d t Z E j hq hZ hN hjd
  unfold sameThrough
  ipra_enter [hi] with [main] using [subst_sameThrough,subst_evalJet,subst_taylorAt]
  exact (same_through_at main hi).eqTrans
    (entry_congr (taylor_count_congr jetEntry _ _ _ _ _ _ _ (succ_add _ _)) (.eqRefl _))

/-- Restriction of `E(Z)` from length `N` and degree bound `d + t` to length `M`, degree bound `d`
and an argument `Z'` agreeing with `Z` through `j ≤ d`. -/
theorem eval_jet_shorter (q F R S d t N M Z Z' E j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hZ : Γ ⊢[PRAAx] jetVanish q F N Z one)
    (hN : Γ ⊢[PRAAx] lt j N) (hM : Γ ⊢[PRAAx] lt j M) (hjd : Γ ⊢[PRAAx] le j d)
    (same : Γ ⊢[PRAAx] sameThrough Z Z' j) :
    Γ ⊢[PRAAx] sameThrough (evalJet q F R S (d + t) N Z E) (evalJet q F R S d M Z' E) j := by
  have one := eval_jet_more q F R S d t N Z E j hq hZ hN hjd
  have two := eval_jet_length q F R S d N M Z E j hN hM
  have three := eval_jet_same_through q F R S d M Z Z' E j hM same
  unfold sameThrough
  ipra_enter [hi] with [one,two,three] using [subst_sameThrough,subst_evalJet]
  exact (same_through_at one hi).eqSymm.eqTrans
    ((same_through_at two hi).eqTrans (same_through_at three hi))

#print axioms taylor_count_congr
#print axioms taylor_at_more
#print axioms eval_jet_more
#print axioms eval_jet_shorter

end LeanProofs.IPRA.Algebra.FiniteSeries
