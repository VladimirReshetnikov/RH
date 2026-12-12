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
open GaussianRationalHorner (horner_canonical)
open GaussianRationalMonicReduction (reducedQuotient reducedRemainder reduction_evaluation
  remainder_succ remainder_length remainder_canonical quotient_length)
open GaussianRationalMonicRemainderUniqueness (sameDecomposition remainder_coefficients_unique_lengths)
open GaussianRationalPolynomialBuffers (zeros zeros_length zeros_evaluation)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qmul_zero_right qzero_add)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalMonicScalarRemainderSpecialization (scalarRows)
open TerminalCrossScalar (rows)
open TerminalIndexSplit (represents)
open private constructed from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalInverseConstant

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
  refine remainder_coefficients_unique_lengths P (reducedQuotient P X m (pred m)) (zeros one)
    (reducedRemainder P X m (pred m)) X m (succ (pred m)) zero
    (monic_length _ _ _) (monic_head _ _ _) (quotient_length _ _ _ _) (zeros_length one)
    (remainder_length _ _ _ _) len (remainder_canonical _ _ _ _) (canonical_rows A m) ?_
  unfold sameDecomposition
  ipra_enter with [hm,len] using [X,P,Foundations.SequenceComposition.subst_length]
  refine (reduction_evaluation _ _ _ _ _ hm (monic_length _ _ _) (monic_head _ _ _)
    (len.eqTrans (Common.pos_of_one_le hm))).eqSymm.eqTrans ?_
  exact ((qadd_congr ((qmul_congr (.eqRefl _) (zeros_evaluation _ _)).eqTrans
    (qmul_zero_right _)) (.eqRefl _)).eqTrans (qzero_add _ (horner_canonical _ _ _))).eqSymm

#print axioms trace_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
