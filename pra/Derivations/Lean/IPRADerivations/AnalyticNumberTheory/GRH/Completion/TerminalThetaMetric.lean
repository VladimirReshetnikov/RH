import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalConstantMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossPolynomial

/-! Lift the rational filling map to a polynomial matrix of constants.
Use its transpose as the first factor of a polynomial inner product.
Both sides of the Gram pairing then see the same ordinary filling map. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaMetric

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open RationalConstantMatrix (buffer buffer_evaluation)
open RationalGaussianEmbedding (embed)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)
open TerminalCrossPolynomial (value dot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev constant (a d : PTm n) := buffer a d

def body : PTm 3 := constant (cell (fstT (var 2)) (var 1) (var 0)) (sndT (var 2))

def filling (F d b N : PTm n) := table body N b (pairT F d)
def linear (F A d b N r j : PTm n) := dot (filling F d b N) A d r j N

ipra_subst constant
ipra_subst filling
ipra_subst linear

theorem at_constant (a d z : PTm n) :
    Γ ⊢[PRAAx] value (constant a d) d z ≐ embed a :=
  buffer_evaluation a d z

theorem at_filling (F d b N z r i : PTm n)
    (hr : Γ ⊢[PRAAx] lt r b) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] cell (matrix F b N) r i ≐ value (cell (filling F d b N) i r) d z := by
  have e : Γ ⊢[PRAAx] cell (filling F d b N) i r ≐ constant (cell F r i) d := by
    refine (table_lookup body N b (pairT F d) i r hi hr).eqTrans ?_
    ipra_eval [body]
  exact (matrix_lookup F b N r i hr hi).eqTrans
    ((TerminalCrossPolynomial.congr e).eqTrans (at_constant _ _ _)).eqSymm

#print axioms at_filling

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaMetric
