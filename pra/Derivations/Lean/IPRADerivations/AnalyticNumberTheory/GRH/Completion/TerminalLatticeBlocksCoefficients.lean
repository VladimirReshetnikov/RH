import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksWalk

/-! Read the descending companion column and reverse it into the
ascending coefficients of the equation for the rational walk. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_sequence subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialMultiplicationMatrix (slot subst_slot slot_range slot_complement)
open GaussianMonicCompanionAction (companion_cell)
open GaussianPolynomialMonicCompanion (monic_tail values_lookup)
open GaussianRationalMonicReduction (singleton_lookup)
open RationalArithmetic (negative subst_negative select_one)
open RationalGaussianEmbedding (embed embed_negative embed_congr scalarZero)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)
open RationalDeterminantPrimeIntegral (subst_integral)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalLocalCoefficient (coefficients subst_coefficients)
open TerminalCrossScalar (rows row_at subst_rows)
open TerminalLatticeKrylov (transition subst_transition modulus col col_at subst_col down subst_down down_at)
open RationalArithmetic (multiply subst_multiply)
open RationalGaussianEmbedding (scalarOne embed_one embed_multiply embed_canonical)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def negativeBody : PTm 2 :=
  multiply scalarOne (negative (entry (fstT (var 1)) (slot (sndT (var 1)) (var 0))))
def ascending (F s : PTm n) := sequence negativeBody s (pairT F s)
ipra_subst ascending

theorem ascending_at (F s i : PTm n) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] entry (ascending F s) i ≐ multiply scalarOne (negative (entry F (slot s i))) := by
  refine (sequence_decode negativeBody (x := pairT F s) hi).eqTrans ?_
  ipra_eval [negativeBody,subst_slot]

theorem integral_ascending (p F s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] TerminalWeightedLocal.coefficients p scalarOne F s) :
    Γ ⊢[PRAAx] coefficients p (ascending F s) s := by
  unfold coefficients
  ipra_enter [hi] with [hp,h] using [Fermat.subst_prime,TerminalWeightedLocal.subst_coefficients,
    subst_integral,subst_entry,subst_ascending]
  exact TerminalLocalCoefficient.transfer _ (ascending_at _ _ _ hi)
    (TerminalWeightedLocal.negate _ _ _ hp (TerminalWeightedLocal.get _ _ _ _ _ h (slot_range _ _ hi)))

theorem transition_entry (F s i : PTm n) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] cell (transition (rows F s) s) i zero ≐ embed (negative (entry F i)) := by
  have hs := le_trans (Common.one_le_succ i) hi
  let M := matrix (rows F s) s one
  let x := embed (scalarZero : PTm n)
  have e := (monic_tail M s x i hi).eqTrans
    ((values_lookup _ _ _ _ hi).eqSymm.eqTrans (TerminalCrossScalar.read F s i hi))
  refine (companion_cell _ _ _ _ hi hs).eqTrans ((select_one _ _ _ (eqb_of_eq (.eqRefl zero))).eqTrans ?_)
  exact (Common.congrPairT (RationalAlgebra.negative_congr (congrFst e))
    (RationalAlgebra.negative_congr (congrSnd e))).eqTrans (embed_negative _).eqSymm

theorem coefficient_column (F s : PTm n) (hs : Γ ⊢[PRAAx] le one s) :
    Γ ⊢[PRAAx] same (col (down (lift (rows (ascending F s) s) s) s) s zero)
      (col (transition (rows F s) s) s zero) s one := by
  unfold same row
  ipra_enter [hi,ht] with [hs] using [subst_col,subst_down,subst_lift,subst_rows,subst_transition,subst_ascending]
  ipra_scope [i,t] sh Δ shifting [F,s]
  have hi' := slot_range _ _ hi
  have e := (entry_congr (row_at (ascending F' s') _ _ hi') (.eqRefl zero)).eqTrans
    ((singleton_lookup _).eqTrans (ascending_at _ _ _ hi'))
  have a := (embed_congr e).eqTrans ((embed_multiply _ _).eqTrans
    ((qmul_congr embed_one (.eqRefl _)).eqTrans (one_mul_canonical _ (embed_canonical _))))
  have g := a.eqTrans (embed_congr
    (RationalAlgebra.negative_congr (entry_congr (.eqRefl _) (slot_complement _ _ hi))))
  exact (col_at _ _ _ _ _ hi ht).eqTrans ((down_at _ _ _ _ hi hs).eqTrans
    ((matrix_lookup _ _ _ _ _ hi' hs).eqTrans (g.eqTrans
      ((transition_entry _ _ _ hi).eqSymm.eqTrans (col_at _ _ _ _ _ hi ht).eqSymm))))

#print axioms ascending_at
#print axioms integral_ascending
#print axioms transition_entry
#print axioms coefficient_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks
