import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramCompression
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums
import IPRADerivations.Core.BlockSum

/-! Flatten the Frobenius energy of a Hermitian Gram table. Rows
are the slow index so that the first row block records all the
correlations with the identity translate. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramSquares

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalNormSquareTransport (value subst_value actual_squared_norm)
open GaussianRationalMetric (qnormSq qnormSq_canonical)
open GaussianRationalFiniteSum (sum)
open GaussianRationalBlockSums (sum_blocks block_body_at)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (right_map_cell subst_rightMap)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)
open SpreadMatrixTrace (diagonal_at read)
open SpreadMatrixCompression (energy column_star)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def atIndex (A N t : PTm n) := cell A (quo t N) (rem t N)

ipra_subst atIndex

def body : PTm 2 :=
  value (atIndex (sndT (var 1)) (fstT (var 1)) (var 0))

theorem body_at (A N t : PTm n) :
    Γ ⊢[PRAAx] inst2 body t (pairT N A) ≐ value (atIndex A N t) := by
  ipra_eval [body,subst_value,subst_atIndex]

theorem real_at (A N t : PTm n) :
    Γ ⊢[PRAAx] fstT (inst2 body t (pairT N A)) ≐ qnormSq (atIndex A N t) :=
  (congrFst ((body_at _ _ _).eqTrans (actual_squared_norm _))).eqTrans
    ((fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point _ (qnormSq_canonical _)))

theorem block_at (A M N i : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hi : Γ ⊢[PRAAx] lt i N) :
    let C := gram A M N
    Γ ⊢[PRAAx] sum (offB body) N (pairT (N*i) (pairT N C)) ≐ cell (gram C N N) i i := by
  intro C
  refine Prf.eqTrans ?_ (right_map_cell (adjoint C N N) C N N N i i hi hi).eqSymm
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hN,hi] using [C,subst_gram,subst_adjoint,subst_scalarData]
  have qr := BlockSum.qr_block (i := Syn.shift i) (Common.pos_of_one_le hN) hj
  have e := column_star (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) (Syn.shift A) (Syn.shift M) (Syn.shift N)
  refine (offset_at body _ _ _).eqTrans ((body_at _ _ _).eqTrans ?_)
  unfold atIndex
  ipra_rw [mul_comm (Syn.shift N) (Syn.shift i),qr.andE₁,qr.andE₂] using [subst_cell,subst_value]
  exact (qmul_congr (read e hi hj).eqSymm
    ((adjoint_at _ _ _ _ _ hi hj).eqSymm.eqTrans (read e hj hi))).eqTrans
      (scalar_body_at _ _ _ _ _).eqSymm

theorem squares (A M N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] sum body (N*N) (pairT N (gram A M N)) ≐ energy (gram A M N) N N := by
  refine (sum_blocks body N N _).eqTrans ?_
  unfold energy SpreadProjectionPairing.pairing SpreadMatrixTrace.tr
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hN] using [subst_gram,subst_rightMap,subst_adjoint]
  rw [diagonal_at]
  exact (block_body_at body _ _ _).eqTrans (block_at _ _ _ _ hN hi)

#print axioms real_at
#print axioms squares

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramSquares
