import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCoefficientColumn

/-! # One coefficient column for the selected and auxiliary packets

The selected prefix stores response lists and support weights. The
suffix stores direct response matrices. Both use the same column of
scaled coefficients, with the layout expected by the reference table. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open RationalArithmetic (select select_one select_zero subst_select)
open TerminalRestrictedMetric (coefficients subst_coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h j u k r : PTm n}

def packetBody : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  let R := cell (fstT a) (var 0) (var 1)
  let S := cell (sndT a) (var 0) (var 1)
  pairT R (select (Signum.sg (monus (fstT b) (var 1))) (sndT b) (pairT S (sndT b)))

def packets (c : PTm 2) (R S m N w u k r : PTm n) :=
  table packetBody u k (pairT (pairT R S) (pairT r (column c m N w)))

ipra_subst packets [subst_table,subst_column]

theorem packets_at (c : PTm 2) (R S m N w r : PTm n)
    (hh : Γ ⊢[PRAAx] lt h u) (hj : Γ ⊢[PRAAx] lt j k) :
    let C := column c m N w
    Γ ⊢[PRAAx] cell (packets c R S m N w u k r) h j ≐
      pairT (cell R h j) (select (Signum.sg (monus r j)) C (pairT (cell S h j) C)) := by
  ipra_table hh hj [packetBody,subst_cell,subst_select,Signum.sg]

theorem selected_packet (c : PTm 2) (R S m N w : PTm n)
    (hh : Γ ⊢[PRAAx] lt h u) (hr : Γ ⊢[PRAAx] le r k) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (packets c R S m N w u k r) h j ≐
      packet c (cell R h j) (cell S h j) m N w :=
  (packets_at c R S m N w r hh (le_trans hj hr)).eqTrans (Common.congrPairT (.eqRefl _)
    (select_one _ _ _ (Common.sg_of_one_le (Common.one_le_monus_of_lt j r hj))))

theorem direct_packet (c : PTm 2) (R S m N w : PTm n)
    (hh : Γ ⊢[PRAAx] lt h u) (hj : Γ ⊢[PRAAx] lt j k) (ha : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] cell (packets c R S m N w u k r) h j ≐ pairT (cell R h j) (column c m N w) :=
  (packets_at c R S m N w r hh hj).eqTrans (Common.congrPairT (.eqRefl _)
    (select_zero _ _ _ ((Common.congrSg ha).eqTrans Signum.sg_zero)))

theorem selected_coefficients (c : PTm 2) (R S m i N w : PTm n)
    (hh : Γ ⊢[PRAAx] lt h u) (hr : Γ ⊢[PRAAx] le r k) (hj : Γ ⊢[PRAAx] lt j r)
    (b : Γ ⊢[PRAAx] coefficients (packet c (cell R h j) (cell S h j) m N w) m i N) :
    Γ ⊢[PRAAx] coefficients (cell (packets c R S m N w u k r) h j) m i N := by
  ipra_rw [selected_packet c R S m N w hh hr hj] using [subst_coefficients]
  exact b

#print axioms packets_at
#print axioms selected_packet
#print axioms direct_packet
#print axioms selected_coefficients

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn
