import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSplitSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedChartBit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFactoredMask
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumLinearity

/-! # Reading a split point on the deep matrix cells

A record contributes a scalar times the sum of its selected values.
The chart test includes the mark, so there is no outer condition on
the row in the resulting formula. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 27500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open PackedRectangle (size subst_size pieceModulus subst_pieceModulus splitData splitMark
  splitKey pieceDepth pointWeights pointWeights_at pointData signatureArgs signatureWeight
  signatureWeight_at chartBit subst_chartBit frameTest_cases pieceBit_cases)
open RationalAlgebra (multiply_congr)
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (rationalEq_of_eq)
open RationalFiniteSum (sum subst_sum termwiseEq subst_term sum_ext)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra (condVal subst_condVal condVal_congr factored_mask isEq_cases)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def chartTerms (F D G B : PTm 2) : PTm 2 :=
  let args := fstT (var 1)
  let s := fstT args
  let t := sndT args
  let v := sndT (var 1)
  let bit := chartBit F G B (fstT (fstT s)) (sndT (fstT s)) (fstT (sndT s))
    (sndT (sndT s)) (fstT t) (fstT v) (fstT (sndT v)) (sndT (sndT v)) (var 0)
  condVal bit (multiply (sndT (sndT t)) (inst2 D (var 0) (fstT (sndT t)))) scalarZero

def chartArgs (p a m L x u C X i w : PTm n) :=
  pairT (splitArgs p a m L x u C) (pairT X (pairT i w))

ipra_subst chartArgs [subst_pairT,subst_splitArgs]

theorem chartTerms_at (F D G B : PTm 2) (p a m L x u C X i w j : PTm n) :
    Γ ⊢[PRAAx] inst2 (chartTerms F D G B) j (chartArgs p a m L x u C X i w) ≐
      condVal (chartBit F G B p a m L x X i w j) (multiply C (inst2 D j u)) scalarZero := by
  ipra_eval! [chartTerms,chartArgs,splitArgs,subst_condVal,subst_chartBit,subst_multiply,
    subst_inst2,subst_scalarZero]

theorem chart_unit_term (F D G B : PTm 2) (p a m L x u C X i w j : PTm n) :
    let b := splitData G B p a m L x i
    let c := condVal (splitMark G p a m L x i w) C scalarZero
    let t := signatureArgs p (a+pieceDepth a) (pieceDepth a) m (m+a) (splitKey G p a m x i) u
    let r := pointData p a m (fstT b) (fstT (sndT b)) (fstT w) (fstT (sndT w)) (sndT (sndT w)) X
    Γ ⊢[PRAAx] inst2 (scaledBody (unitTerms (pointWeights F) (signatureWeight D))) j
        (pairT c (massData (pieceModulus p a) m t r)) ≐
      inst2 (chartTerms F D G B) j (chartArgs p a m L x u C X i w) := by
  intro b c t r
  have s := signatureWeight_at (Γ := Γ) D p (a+pieceDepth a) (pieceDepth a) m (m+a)
    (splitKey G p a m x i) u j
  have y := pointWeights_at (Γ := Γ) F p a m (fstT b) (fstT (sndT b))
    (fstT w) (fstT (sndT w)) (sndT (sndT w)) X j
  refine ipra_chain [scaled_term _ j c _,
    multiply_congr (.eqRefl c) (unitTerms_at _ _ (pieceModulus p a) m t r j),
    multiply_congr (.eqRefl c) (multiply_congr y (condVal_congr (.eqRefl _) s (.eqRefl scalarZero))),
    ?_,← chartTerms_at F D G B p a m L x u C X i w j]
  exact factored_mask C (inst2 D j u) (Common.eqb_zero_or_one _ _) (frameTest_cases _ _ _ _)
    (Common.eqb_zero_or_one _ _) (pieceBit_cases F _ _ _ _ _ _ _ _ _) (isEq_cases _ _)

theorem splitPoint_chart (F D G B : PTm 2) (p a m L x u C X i w : PTm n) :
    Γ ⊢[PRAAx] splitPoint F D G B p a m L x u C X i w ≐
      sum (chartTerms F D G B) (size (pieceModulus p a) m m) (chartArgs p a m L x u C X i w) := by
  refine (sum_homogeneous _ _ _ _).eqSymm.eqTrans ?_
  apply sum_ext
  unfold termwiseEq
  ipra_enter [_hj] using [subst_term,subst_rationalEq,subst_size,subst_pieceModulus,subst_chartArgs,
    subst_pairT,subst_condVal,PackedRectangle.subst_splitMark,subst_scalarZero,subst_massData,
    PackedRectangle.subst_signatureArgs,PackedRectangle.subst_pieceDepth,PackedRectangle.subst_splitKey,
    PackedRectangle.subst_pointData,subst_fstT,subst_sndT,PackedRectangle.subst_splitData]
  exact rationalEq_of_eq (chart_unit_term F D G B _ _ _ _ _ _ _ _ _ _ _)

#print axioms chartTerms_at
#print axioms chart_unit_term
#print axioms splitPoint_chart

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
