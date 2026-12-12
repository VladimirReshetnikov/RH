import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexSelectedCode

/-! Extend the selected change by a scalar diagonal on the remaining
columns. The price uses exactly the old selected polynomial table. -/

set_option autoImplicit false
set_option maxHeartbeats 310000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open RationalArithmetic (select select_one select_zero)
open RationalPolynomialBuffersGaussianEmbedding (zeros)
open TerminalIndexedMatrix (same sameRow)
open TerminalWeightedCount (flag short long)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coordinate (A k d X i j : PTm n) :=
  let z := zeros (succ d)
  select (flag k i) (select (eqb i j) z X) (select (flag k j) z (cell A i j))

def basisBody : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  coordinate (fstT a) (sndT a) (fstT b) (sndT b) (var 0) (var 1)

def basis (A k d X l : PTm n) :=
  table basisBody l l (pairT (pairT A k) (pairT d X))

ipra_subst coordinate
ipra_subst basis

theorem read (A k d X l i j : PTm n) (hi : Γ ⊢[PRAAx] lt i l) (hj : Γ ⊢[PRAAx] lt j l) :
    Γ ⊢[PRAAx] cell (basis A k d X l) i j ≐ coordinate A k d X i j := by
  refine (table_lookup basisBody l l (pairT (pairT A k) (pairT d X)) i j hi hj).eqTrans ?_
  ipra_eval [basisBody]

theorem selected (A k d X l : PTm n) (hk : Γ ⊢[PRAAx] le k l) :
    Γ ⊢[PRAAx] same (basis A k d X l) A k := by
  unfold same sameRow
  ipra_enter [hi,hj] with [hk] using [subst_basis]
  have a := lt_of_lt_of_le hi hk
  have b := lt_of_lt_of_le hj hk
  exact (read _ _ _ _ _ _ _ a b).eqTrans ((select_one _ _ _ (short _ _ hi)).eqTrans
    (select_one _ _ _ (short _ _ hj)))

theorem selected_code (F m A k d X l : PTm n) (hk : Γ ⊢[PRAAx] le k l) :
    Γ ⊢[PRAAx] TerminalCrossScalar.scalar F m (basis A k d X l) k d ≐
      TerminalCrossScalar.scalar F m A k d :=
  reduced_code _ _ _ _ _ _ (selected A k d X l hk)

theorem diagonal (A k d X l i : PTm n) (hi : Γ ⊢[PRAAx] lt i l) (low : Γ ⊢[PRAAx] le k i) :
    Γ ⊢[PRAAx] cell (basis A k d X l) i i ≐ X :=
  (read _ _ _ _ _ _ _ hi hi).eqTrans ((select_zero _ _ _ (long _ _ low)).eqTrans
    (select_one _ _ _ (eqb_of_eq (.eqRefl i))))

theorem below (A k d X l i j : PTm n) (hi : Γ ⊢[PRAAx] lt i l)
    (low : Γ ⊢[PRAAx] le k i) (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] cell (basis A k d X l) i j ≐ zeros (succ d) :=
  (read _ _ _ _ _ _ _ hi (lt_of_lt_of_le hj (le_of_lt hi))).eqTrans ((select_zero _ _ _ (long _ _ low)).eqTrans
    (select_zero _ _ _ (eqb_of_ne (show Γ ⊢[PRAAx] neg (i ≐ j) from .impI ((Common.ne_of_lt hj).wk.impE Prf.hyp0.eqSymm)))))

#print axioms selected_code
#print axioms diagonal
#print axioms below

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
