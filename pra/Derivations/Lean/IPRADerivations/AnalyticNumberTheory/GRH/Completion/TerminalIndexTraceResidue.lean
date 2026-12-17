import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConstantRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexFrameLocal

/-! A scalar recovered in the power basis of the trace field is
already its own monic remainder. Use the zero quotient and uniqueness
of remainders on the constructed coefficient lists. -/

set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialMonicCompanion (monic_length monic_head values_length)
open GaussianRationalMonicReduction (remainder_succ)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalMonicScalarRemainderSpecialization (scalarRows)
open TerminalCrossScalar (rows)
open TerminalIndexSplit (represents)
open RationalMonicConstantRows (constructed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem trace_residue (F m A : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] represents F m (rows A m) (scalarRows (rows A m) m) (pred m) := by
  let P := polynomial F m
  let X := scalarRows (rows A m) m
  have len : Γ ⊢[PRAAx] Foundations.SequenceComposition.length X ≐ m := values_length _ _ _
  unfold represents
  apply Prf.eqSymm
  refine constructed GaussianRationalPolynomialBuffers.addBody _ _ X m m _ _
    (remainder_succ P X m (pred m)) (.eqRefl _) (.eqRefl _) ?_
  refine RationalConstantRemainder.remainder_of_evaluation P X X m (pred m) hm
    (monic_length _ _ _) (monic_head _ _ _) (len.eqTrans (Common.pos_of_one_le hm))
    len (canonical_rows A m) ?_
  exact .allI (.eqRefl _)

#print axioms trace_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
