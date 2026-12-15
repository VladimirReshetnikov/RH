import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalFullRank
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalInverseProducer

/-! Nonvanishing of the three corrected Gram factors gives full computed rank. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalCrossScalar (ready shaped)

namespace TerminalInverseRank

export PhiLower (prime_two)
export RationalNonzero (ne_zero_of_nonzero nonzero_of_ne_zero)
export RationalFullRank (full_of_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem regular_of_nonzero (A m : PTm n) (h : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] TerminalInverseColumn.regular A m :=
  RationalFullRank.full_of_nonzero A m h

end TerminalInverseRank

namespace TerminalCorrectedGram.Data

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Data n)

theorem nonzero_of_factors (r : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hd : Γ ⊢[PRAAx] nonzero (norm a.F a.D a.degree))
    (hg : Γ ⊢[PRAAx] nonzero (norm a.F a.G a.degree))
    (hz : Γ ⊢[PRAAx] nonzero (norm a.F a.Z a.degree)) :
    Γ ⊢[PRAAx] nonzero (a.q r) :=
  (TerminalCorrectedElement.valuation two a.F a.D a.G a.Z a.degree (a.auxiliary r)
    TerminalInverseRank.prime_two hm (sequence_length _ _ _) (shaped _ _)
    (ready _ _ _ _ _ hm).andE₂.andE₂ (shaped _ _) (shaped _ _) hd hg hz).andE₁

theorem full_of_nonzero (r : PTm n) (h : Γ ⊢[PRAAx] nonzero (a.q r)) :
    Γ ⊢[PRAAx] a.full r :=
  TerminalInverseRank.regular_of_nonzero (a.A r) a.degree h

theorem full_of_factors (r : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hd : Γ ⊢[PRAAx] nonzero (norm a.F a.D a.degree))
    (hg : Γ ⊢[PRAAx] nonzero (norm a.F a.G a.degree))
    (hz : Γ ⊢[PRAAx] nonzero (norm a.F a.Z a.degree)) :
    Γ ⊢[PRAAx] a.full r :=
  a.full_of_nonzero r (a.nonzero_of_factors r hm hd hg hz)

#print axioms nonzero_of_factors
#print axioms full_of_nonzero
#print axioms full_of_factors

end TerminalCorrectedGram.Data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
