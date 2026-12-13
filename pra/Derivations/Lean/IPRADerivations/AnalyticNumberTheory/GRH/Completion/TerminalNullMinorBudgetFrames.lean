import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetTable

/-! Build the matrices and the associated determinant fee table
from a rational basis at each site and height. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orderFees : PTm 3 := weight (cell (var 2) (var 0) (var 1)) (var 1)

def matrixBody : PTm 3 :=
  let d := sndT (var 2)
  let h := var 1
  let s := var 0
  scaleRows (fstT (var 2)) (RationalRowSpanGaussianEmbedding.matrix (cell (fstT d) s h) h h)
    (cell (sndT d) s h) h

variable (a : FamilyNetwork n)

def fees (D I : PTm n) := table orderFees a.Q a.N (exponents a D I)
def matrices (D I A : PTm n) :=
  table matrixBody a.Q a.N (pairT a.p (pairT A (exponents a D I)))

theorem fees_at (D I s h : PTm n)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hh : Γ ⊢[PRAAx] lt h a.N) :
    Γ ⊢[PRAAx] cell (fees a D I) s h ≐ weight (cell (exponents a D I) s h) h := by
  refine (table_lookup orderFees _ _ _ _ _ hs hh).eqTrans ?_
  ipra_eval [orderFees,subst_weight,subst_cell]

theorem matrices_at (D I A s h : PTm n)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hh : Γ ⊢[PRAAx] lt h a.N) :
    Γ ⊢[PRAAx] cell (matrices a D I A) s h ≐
      scaleRows a.p (RationalRowSpanGaussianEmbedding.matrix (cell A s h) h h)
        (cell (exponents a D I) s h) h := by
  refine (table_lookup matrixBody _ _ _ _ _ hs hh).eqTrans ?_
  ipra_eval [matrixBody,subst_scaleRows,RationalRowSpanGaussianEmbedding.subst_matrix,subst_cell]

#print axioms fees_at
#print axioms matrices_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
