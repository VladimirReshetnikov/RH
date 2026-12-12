import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossPolynomial
import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticCoefficientValues
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.GaussianTranslatedNonconstant
import IPRADerivations.Analysis.RationalArithmetic.Spans.Membership.RationalRowSpanGaussianEmbedding
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.RewriteTactics

/-! Lift the rational filling map to a polynomial matrix of constants.
Use its transpose as the first factor of a polynomial inner product.
Both sides of the Gram pairing then see the same ordinary filling map. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaMetric

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalMonicReduction (singleton singleton_length singleton_lookup)
open GaussianRationalSyntheticCoefficientValues (singleton_evaluation)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open RationalGaussianEmbedding (embed embed_canonical embed_congr)
open RationalPolynomialBuffersGaussianEmbedding (leftPad pad_embedded_entries)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length coefficient_lookup)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)
open TerminalCrossPolynomial (value dot transport)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def constant (a d : PTm n) := leftPad (singleton a) d

def body : PTm 3 := constant (cell (fstT (var 2)) (var 1) (var 0)) (sndT (var 2))

def filling (F d b N : PTm n) := table body N b (pairT F d)
def linear (F A d b N r j : PTm n) := dot (filling F d b N) A d r j N

ipra_subst constant
ipra_subst filling
ipra_subst linear

theorem at_constant (a d z : PTm n) :
    Γ ⊢[PRAAx] value (constant a d) d z ≐ embed a := by
  let C := singleton a
  let Q := coefficients C (length C)
  have len : Γ ⊢[PRAAx] length C ≐ one := singleton_length a
  have width := (congrAdd (.eqRefl d) len).eqTrans (succ_eq_add_one d).eqSymm
  have h := pad_embedded_entries (Γ := Γ) C d
  ipra_rw [width] at h
  have hQ : Γ ⊢[PRAAx] length Q ≐ length C := coefficients_length _ _
  have hL := (GaussianRationalPolynomialBuffers.pad_length Q d).eqTrans
    ((congrAdd (.eqRefl d) hQ).eqTrans width)
  have first := (coefficient_lookup C (length C) zero (le_congr (.eqRefl _) len.eqSymm (le_refl one))).eqTrans
    (embed_congr (singleton_lookup a))
  exact (transport _ _ _ _ hL h).eqTrans ((GaussianRationalPolynomialBuffers.pad_evaluation Q d z).eqTrans
    ((singleton_evaluation Q z (hQ.eqTrans len)).eqSymm.eqTrans
      ((recode_congr first).eqTrans (recode_eq _ (embed_canonical a)))))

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
