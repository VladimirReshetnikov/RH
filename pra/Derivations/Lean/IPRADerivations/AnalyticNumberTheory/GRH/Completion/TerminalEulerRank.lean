import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalEulerQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalInverseLift

/-! A single rank test on the modulus replaces the external
separability polynomial. The test concerns X C′, so C must also
have nonzero constant term. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open GaussianPolynomialMonicCompanion (monic_head monic_length values_length)
open GaussianRationalEulerDerivative (eulerCoefficients euler_length)
open GaussianRationalMonicReduction (constant reducedQuotient reducedRemainder quotient_length)
open GaussianRationalMonicRemainderUniqueness (sameDecomposition)
open GaussianRationalPolynomialProduct (product)
open GaussianRationalSyntheticDivision (qone)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalMonicScalarRemainderSpecialization (scalarRows)
open TerminalCrossScalar (rows shaped)
open TerminalEulerQuotient (original eulerQuotient productQuotient residue)
open TerminalEulerRows (element)
open TerminalInverseColumn (regular inverse)
open TerminalInverseLift (combine)

namespace TerminalEulerRank

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matrix (P m : PTm n) := multiplicationMatrix (rows P m) (element P m) m
def test (P m : PTm n) := regular (matrix P m) m
def solution (P m : PTm n) := inverse (matrix P m) m
def U (P m : PTm n) := scalarRows (rows (solution P m) m) m
def E (P m : PTm n) := eulerCoefficients (original P m) m
def Q (P m : PTm n) := productQuotient (rows P m) (element P m) (rows (solution P m) m) m
def S (P m : PTm n) := product (U P m) (E P m) (pred m) m

ipra_subst matrix [TerminalCrossScalar.subst_rows]
ipra_subst test
ipra_subst solution
ipra_subst U [TerminalCrossScalar.subst_rows]
ipra_subst E
ipra_subst Q [TerminalCrossScalar.subst_rows]
ipra_subst S

theorem decomposed (P m : PTm n) (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] test P m) :
    Γ ⊢[PRAAx] sameDecomposition (original P m)
      (reducedQuotient (original P m) (S P m) m (pred m+m))
      (combine (U P m) (eulerQuotient P m) (Q P m) (pred m) (succ m))
      (reducedRemainder (original P m) (S P m) m (pred m+m)) (constant qone m) := by
  unfold sameDecomposition
  ipra_enter with [hm,h]
  ipra_scope z sh Δ shifting [P,m]
  let F := rows P' m'
  let G := element P' m'
  have unit := TerminalEulerQuotient.unit F G m' z hm (sequence_length _ _ _) (shaped _ _)
    (TerminalEulerRows.shape P' m') h
  exact TerminalInverseLift.decomposition (original P' m') (E P' m') (U P' m') (eulerQuotient P' m')
    (Q P' m') (scalarRows G m') m' (pred m') (succ m') m' z hm (monic_length _ _ _)
    (monic_head _ _ _) (euler_length _ _) ((values_length _ _ _).eqTrans (Common.pos_of_one_le hm))
    (quotient_length _ _ _ _) (residue P' m' z hm) unit

theorem solved (P m : PTm n) (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] test P m) :
    Γ ⊢[PRAAx] TerminalCrossInverse.inverse (original P m) m (U P m) (pred m) (E P m) m :=
  TerminalInverseLift.lifted (original P m) (E P m) (U P m) (eulerQuotient P m) (Q P m)
    m (pred m) (succ m) m hm (monic_length _ _ _) (monic_head _ _ _) (decomposed P m hm h)

end TerminalEulerRank

namespace TerminalCorrectedGram.Data

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Data n)

def eulerRank := TerminalEulerRank.test a.modulus a.degree
def separator := TerminalEulerRank.solution a.modulus a.degree

theorem separable_of_rank (hm : Γ ⊢[PRAAx] le one a.degree) (h : Γ ⊢[PRAAx] a.eulerRank) :
    Γ ⊢[PRAAx] a.separable a.separator :=
  TerminalEulerRank.solved a.modulus a.degree hm h

#print axioms separable_of_rank

end TerminalCorrectedGram.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
