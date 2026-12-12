import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexBlockIdentity

/-! The twisted volume can be verified before field reduction.
Allow a polynomial multiple of the common modulus, so the comparison
also applies when the twist is an identity only in the quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminant (determinant_length)
open GaussianRationalMonicProductRemainder (productDecomposition)
open GaussianRationalMonicReduction (reducedRemainder)
open RationalMonicExactEmbeddingCap (polynomial)
open TerminalCorrectedGram (Data)
open TerminalCrossScalar (reduced)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gramPolynomial (a : Data n) := raw a.pairing a.columnCount (a.entryDegree+a.entryDegree)
def width (a : Data n) := a.columnCount*(a.entryDegree+a.entryDegree)

theorem gram_represents (a : Data n) (hm : Γ ⊢[PRAAx] le one a.degree) :
    Γ ⊢[PRAAx] represents a.F a.degree a.D (gramPolynomial a) (width a) :=
  reduced a.modulus a.degree a.pairing a.columnCount (a.entryDegree+a.entryDegree) hm

private theorem size (a : Data n) : Γ ⊢[PRAAx] length (gramPolynomial a) ≐ succ (width a) :=
  determinant_length _ _ _

theorem volume_of_witness (a : Data n) (P Q Z t W w : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (hz : Γ ⊢[PRAAx] length Z ≐ succ t) (hw : Γ ⊢[PRAAx] length W ≐ succ w)
    (rep : Γ ⊢[PRAAx] represents a.F a.degree a.Z Z t)
    (e : Γ ⊢[PRAAx] productDecomposition (polynomial a.F a.degree) (gramPolynomial a) Z W
      (reducedRemainder (polynomial a.F a.degree) (gramPolynomial (changed a P Q)) a.degree (width a))) :
    Γ ⊢[PRAAx] paired a.F (changed a P Q).D a.D a.Z a.degree :=
  paired_of_witness a.F a.degree a.D a.Z (changed a P Q).D (gramPolynomial a) Z
    (gramPolynomial (changed a P Q)) W (width a) t (width a) w hm (size a) hz hw
    (gram_represents a hm) rep (gram_represents (changed a P Q) hm) e

theorem volume_of_product (a : Data n) (P Q Z t : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (hz : Γ ⊢[PRAAx] length Z ≐ succ t)
    (rep : Γ ⊢[PRAAx] represents a.F a.degree a.Z Z t)
    (e : Γ ⊢[PRAAx] multiplies (gramPolynomial a) Z (gramPolynomial (changed a P Q))) :
    Γ ⊢[PRAAx] paired a.F (changed a P Q).D a.D a.Z a.degree :=
  paired_of_product a.F a.degree a.D a.Z (changed a P Q).D (gramPolynomial a) Z
    (gramPolynomial (changed a P Q)) (width a) t (width a) hm (size a) hz (size (changed a P Q))
    (gram_represents a hm) rep (gram_represents (changed a P Q) hm) e

#print axioms gram_represents
#print axioms volume_of_witness
#print axioms volume_of_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
