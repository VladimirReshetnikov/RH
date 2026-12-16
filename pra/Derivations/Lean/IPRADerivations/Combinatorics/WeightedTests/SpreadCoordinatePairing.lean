import IPRADerivations.Combinatorics.WeightedTests.SpreadResiduePermute
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueSeparation
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueWave

/-! # The finite coordinate pairing and differences of its columns

Only the dual label carries the dimension and the modulus.
The first input ranges over all packed vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueKernel (range wave)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q k x y : PTm n}

def dualCode (q k y : PTm n) := pairT y (pairT k q)
def columns (q k x y : PTm n) := pairT (dualCode q k x) (dualCode q k y)
def readQ : PTm 2 := var 1

ipra_subst dualCode
ipra_subst columns

def pairing : PTm 2 :=
  let kq := sndT (var 1)
  let q := sndT kq
  rem (dot q (fstT kq) (var 0) (fstT (var 1))) q

def differenceForm : PTm 2 :=
  let b := sndT (var 1)
  let kq := sndT b
  let q := sndT kq
  let k := fstT kq
  dot q k (var 0) (minusVec q k (fstT (fstT (var 1))) (fstT b))

theorem pairing_at (q k i x : PTm n) :
    Γ ⊢[PRAAx] inst2 pairing i (dualCode q k x) ≐ rem (dot q k i x) q := by
  ipra_eval [pairing,dualCode,subst_dot]

theorem differenceForm_at (q k i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 differenceForm i (columns q k x y) ≐ dot q k i (minusVec q k x y) := by
  ipra_eval [differenceForm,columns,dualCode,subst_dot,subst_minusVec]

theorem columns_modulus (q k x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (formModulus readQ) zero (columns q k x y) ≐ q := by
  change Γ ⊢[PRAAx] inst2 (formModulus readQ) zero
    (pairT (dualCode q k x) (pairT y (pairT k q))) ≐ q
  refine (formModulus_at _ _ _ _ _).eqTrans ?_
  simp only [readQ,inst2,Syn.subst_var,Matrix.cons_val_one]
  exact .eqRefl _

theorem columns_width (q k x y : PTm n) :
    Γ ⊢[PRAAx] width (columns q k x y) ≐ k := by
  unfold width columns dualCode
  ipra_pair_simp

theorem pairing_range (k x : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] range (wave pairing) (pw q k) q (dualCode q k x) := by
  unfold range
  ipra_enter [_hi] with [hq] using [subst_inst2,subst_dualCode]
  exact lt_congr (pairing_at _ _ _ _).eqSymm (.eqRefl _) (div_mod_at (Common.pos_of_one_le hq)).andE₂

theorem difference_linear (k x y : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] linearForm differenceForm q k (columns q k x y) := by
  refine .andI ?_ ?_
  · unfold scalarForm
    ipra_enter [_hi] with [hq] using [subst_scalarAt,subst_columns]
    unfold scalarAt
    ipra_enter [_ha] with [hq] using [subst_inst2,subst_scaled,subst_columns]
    ipra_rw [differenceForm_at,differenceForm_at]
    exact dot_scaled _ _ _ _ hq
  · ipra_enter [_hi] with [hq] using [subst_additiveAt,subst_columns]
    unfold additiveAt
    ipra_enter [_hj] with [hq] using [subst_inst2,subst_plusVec,subst_columns]
    ipra_rw [differenceForm_at,differenceForm_at,differenceForm_at]
    exact dot_plus _ _ _ _ hq

theorem difference_separates (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] zeroForm differenceForm (pw q k) q (columns q k x y)) :
    Γ ⊢[PRAAx] minusVec q k x y ≐ zero := by
  refine dot_separates hq (minusVec_lt _ _ _ (le_trans Common.one_le_two hq)) ?_
  ipra_enter [hi] using [subst_dot,subst_minusVec]
  have r := h.allOpen
  simp only [Syn.shift,subst_columns,subst_ap2] at r
  exact (congrAp2 remF (differenceForm_at _ _ _ _ _).eqSymm (.eqRefl _)).eqTrans (r.wk.impE hi)

#print axioms pairing_range
#print axioms difference_linear
#print axioms difference_separates

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
