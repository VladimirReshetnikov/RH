import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleJetGerm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleSumGerm

/-!
# The low coefficients of the germ of a weighted pole sum do not depend on its degree

`PoleSumGerm.poleSumGerm P W N c d` is the coefficientwise sum
(`PrimeWindowTowerModelTableSum.tableSum`) over `i < N` of the rows
`W_i·poleGerm P_i c d` (`ModelGermPole.poleGerm`, scaled by the weight). `jetEqual P N Q M H`
(`Analysis.GaussianPolynomialLowJetProduct`): the tables `P`, `Q` of the degrees `N`, `M` have the
same coefficients of the exponents `0, …, H`.

## Results (arbitrary terms, arbitrary context; no hypothesis on the poles, the weights, the
centre or the number of rows)

* `row_entry`, `row_entry_low`: the coefficient of the exponent `e` of a row is
  `W_i·(poleGerm P_i c d)_e`, and for `e ≤ K ≤ d` it is the same in the degrees `d` and `K`
  (`PoleJetGerm.pole_germ_entry_low`);
* `pole_sum_entry_low`: **the coefficient of the exponent `e ≤ K` of `poleSumGerm P W N c d` is that
  of `poleSumGerm P W N c K`, for `K ≤ d`** (induction on the number `N` of rows);
* `pole_sum_germ_jet`: **`jetEqual (poleSumGerm P W N c d) d (poleSumGerm P W N c K) K K` for
  `K ≤ d`**: the hypotheses `jt`, `ju` of `FootLowerPolar.polar_chart_low` (with `N = length P`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleJetSum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianPolynomialLowJetProduct (jetEqual)
open GaussianRationalLowCoefficientConvolution (exponent_inside)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalCoefficientScaling (scaled_lookup)
open GaussianRationalPolynomialBuffers (added_lookup zeros_lookup)
open PrimeWindowTowerModelTableSum (tableSum table_sum_zero table_sum_succ)
open ModelGermPole (poleGerm pole_germ_length)
open PoleSumGerm (poleSumGerm subst_poleSumGerm sumData weightedRowF row_at row_zero_length)
open PoleJetGerm (pole_germ_entry_low)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The rows -/

/-- The coefficient of the exponent `e` of the row with the index `i`. -/
theorem row_entry (P W c d i e : PTm n) :
    Γ ⊢[PRAAx] entry (ap2 weightedRowF i (sumData P W c d)) (monus d e) ≐
      qmul (entry W i) (entry (poleGerm (entry P i) c d) (monus d e)) :=
  (entry_congr (row_at P W c d i) (.eqRefl _)).eqTrans
    (scaled_lookup _ _ _
      (lt_congr (.eqRefl _) (pole_germ_length _ c d).eqSymm
        (Common.lt_succ_of_le (Common.monus_le_self d e))))

/-- The coefficient of the exponent `e ≤ K` of a row is the same in the degrees `d ≥ K` and
`K`. -/
theorem row_entry_low (P W c d K i e : PTm n) (hK : Γ ⊢[PRAAx] le K d)
    (he : Γ ⊢[PRAAx] le e K) :
    Γ ⊢[PRAAx] entry (ap2 weightedRowF i (sumData P W c d)) (monus d e) ≐
      entry (ap2 weightedRowF i (sumData P W c K)) (monus K e) :=
  (row_entry P W c d i e).eqTrans
    ((qmul_congr (.eqRefl _) (pole_germ_entry_low _ c d K e hK he)).eqTrans
      (row_entry P W c K i e).eqSymm)

/-! ### The sum of the rows -/

/-- The coefficients of the empty sum are zero. -/
theorem pole_sum_entry_zero (P W c d e : PTm n) :
    Γ ⊢[PRAAx] entry (poleSumGerm P W zero c d) (monus d e) ≐ GaussianRationalHorner.qzero :=
  (entry_congr (table_sum_zero weightedRowF (sumData P W c d)) (.eqRefl _)).eqTrans
    (zeros_lookup _ _
      (lt_congr (.eqRefl _) (row_zero_length P W c d).eqSymm
        (Common.lt_succ_of_le (Common.monus_le_self d e))))

/-- The coefficient of the exponent `e` of the sum of `N + 1` rows. -/
theorem pole_sum_entry_succ (P W N c d e : PTm n) :
    Γ ⊢[PRAAx] entry (poleSumGerm P W (succ N) c d) (monus d e) ≐
      qadd (entry (poleSumGerm P W N c d) (monus d e))
        (entry (ap2 weightedRowF N (sumData P W c d)) (monus d e)) :=
  (entry_congr (table_sum_succ weightedRowF (sumData P W c d) N) (.eqRefl _)).eqTrans
    (added_lookup _ _ _ _
      (lt_congr (.eqRefl _) (row_zero_length P W c d).eqSymm
        (Common.lt_succ_of_le (Common.monus_le_self d e))))

/-- The statement of `pole_sum_entry_low` for `N` rows. -/
def sumLaw (P W c d K e N : PTm n) : Fm PTm n :=
  le K d ⟶ le e K ⟶
    entry (poleSumGerm P W N c d) (monus d e) ≐ entry (poleSumGerm P W N c K) (monus K e)

ipra_subst sumLaw

/-- **The coefficient of the exponent `e ≤ K` of the germ of a weighted pole sum does not depend
on the degree `d ≥ K`.** -/
theorem pole_sum_entry_low (P W N c d K e : PTm n) (hK : Γ ⊢[PRAAx] le K d)
    (he : Γ ⊢[PRAAx] le e K) :
    Γ ⊢[PRAAx] entry (poleSumGerm P W N c d) (monus d e) ≐
      entry (poleSumGerm P W N c K) (monus K e) := by
  have all : Γ ⊢[PRAAx] .all (sumLaw (Syn.shift P) (Syn.shift W) (Syn.shift c) (Syn.shift d)
      (Syn.shift K) (Syn.shift e) (var 0)) := by
    ipra_qfind (by trivial) [subst_sumLaw]
    · exact .impI (.impI
        ((pole_sum_entry_zero P W c d e).eqTrans (pole_sum_entry_zero P W c K e).eqSymm))
    · refine .impI (.impI ?_)
      exact (pole_sum_entry_succ _ _ _ _ _ _).eqTrans
        ((qadd_congr (.impE (.impE Prf.hyp2 Prf.hyp1) Prf.hyp0)
            (row_entry_low _ _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)).eqTrans
          (pole_sum_entry_succ _ _ _ _ _ _).eqSymm)
  have gate : Γ ⊢[PRAAx] sumLaw P W c d K e N := by
    simpa only [subst_sumLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
      all.allE N
  exact .impE (.impE gate hK) he

/-- **The germs of a weighted pole sum of the degrees `d` and `K ≤ d` at the same centre have the
same jet of the order `K`**: the hypotheses `jt`, `ju` of `FootLowerPolar.polar_chart_low`. -/
theorem pole_sum_germ_jet (P W N c d K : PTm n) (hK : Γ ⊢[PRAAx] le K d) :
    Γ ⊢[PRAAx] jetEqual (poleSumGerm P W N c d) d (poleSumGerm P W N c K) K K := by
  unfold jetEqual
  ipra_enter [he0] with [hK] using [subst_poleSumGerm]
  have he := Order.le_of_lt_succ he0
  exact (exponent_inside _ _ _ (le_trans he hK)).eqTrans
    ((pole_sum_entry_low _ _ _ _ _ _ (var 0) hK he).eqTrans (exponent_inside _ _ _ he).eqSymm)

#print axioms row_entry_low
#print axioms pole_sum_entry_low
#print axioms pole_sum_germ_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleJetSum
