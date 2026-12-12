import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGramPrice

/-! A natural upper bound for every diagonal cell of a rational
Gram matrix, computed by summing its real diagonal numerators. -/

set_option autoImplicit false
set_option maxHeartbeats 120000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborGramPrice

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRealArithmetic (numerator positive_congr subst_positive)
open GaussianRationalNaturalScale (subst_naturalPoint)
open GaussianRationalMetric (subst_qsub)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadOrthogonalProjector (gram subst_gram)
open SpreadMatrixTrace (same subst_same read)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A H b i N C : PTm n}

def amount (A i : PTm n) := numerator (fstT (cell A i i))
def price : PTm 2 := amount (var 1) (var 0)
def cost (A N : PTm n) := ap2 (sumF price) N A

ipra_subst amount [numerator,RationalSupMetric.numeratorOf,ZT.subst,subst_cell]
ipra_subst cost

theorem price_at (A i : PTm n) :
    inst2 price i A = numerator (fstT (cell A i i)) := by
  change inst2 price i A = amount A i
  simp only [price,inst2,subst_amount,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem paid (h : Γ ⊢[PRAAx] same A (gram H b N) N N) (c : Γ ⊢[PRAAx] le (cost A N) C) :
    Γ ⊢[PRAAx] SpreadNeighborGramFrame.diagonal A N C := by
  ipra_enter [hi] with [h,c] using [subst_cost,subst_same,subst_gram,subst_positive,subst_qsub,
    subst_naturalPoint,subst_cell]
  refine upper (positive_congr (read h hi hi).eqSymm (diagonal _ _ hi)) ?_
  have a := le_trans (term_le_sum price hi) c
  rw [price_at] at a
  exact a

#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborGramPrice
