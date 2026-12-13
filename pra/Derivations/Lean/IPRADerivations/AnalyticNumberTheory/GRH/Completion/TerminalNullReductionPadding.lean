import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionBasis
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalZeroTail

/-! Drop padded marked columns when reading a valid retained digit. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalIntegerNormalization (normalize normalize_preserves_value normalize_integer integerCode)
open RationalGaussianEmbedding (embed subst_embed)
open SpreadCodedPAdicIntegrality (sDivisible_of_represents sDivisible_normalize sDivisible_zero_exp)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open GaussianRationalHorner (qmul subst_qmul qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalFubini (rowBody row_entry rowSumBody row_sum_at)
open GaussianRationalTupleExpansion (rowProduct subst_rowProduct)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalIntegralCoefficientCertificate (integerScalar subst_integerScalar)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (X E : PTm 1) (Y : PTm 3)

theorem projected_live_cell (s i v t x : PTm n)
    (hv : Γ ⊢[PRAAx] lt (digit (inst1 E x) v s) (retainedSize (inst1 X x) s))
    (hi : Γ ⊢[PRAAx] lt i (tupleLocalSize (inst1 X x) s)) :
    Γ ⊢[PRAAx] inst2 (rowBody (projectedCell X E Y)) i (pairT s (pairT v (pairT t x))) ≐
      qmul (inst3 Y s i (pairT t x)) (integerScalar
        (cell (straightTable (inst1 X x) s) (digit (inst1 E x) v s) i)) :=
  (row_entry _ _ _ _).eqTrans ((projected_cell_at _ _ _ _ _ _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (local_change_at _ _ _ _ hv hi)))

theorem projected_row_short (s v t x D : PTm n)
    (hv : Γ ⊢[PRAAx] lt (digit (inst1 E x) v s) (retainedSize (inst1 X x) s))
    (hD : Γ ⊢[PRAAx] le (tupleLocalSize (inst1 X x) s) D) :
    Γ ⊢[PRAAx] GaussianRationalFubini.row (projectedCell X E Y) s D (pairT v (pairT t x)) ≐
      GaussianRationalFubini.row (projectedCell X E Y) s (tupleLocalSize (inst1 X x) s)
        (pairT v (pairT t x)) := by
  refine RetainedGaussianZeroTail.sum_without_zero_tail _ _ _ _ hD ?_
  ipra_enter [_hi,large] with [hv] using [subst_tupleLocalSize,subst_retainedSize,subst_inst1,
    subst_digit,subst_pairT,subst_qzero]
  rw [← GaussianRationalFubini.row_body_at]
  refine (row_entry _ _ _ _).eqTrans ((projected_cell_at _ _ _ _ _ _ _ _).eqTrans ?_)
  refine (qmul_congr (.eqRefl _) ?_).eqTrans (qmul_zero_right _)
  exact (keep_good _ _ _ hv).eqTrans (keep_bad _ _ _ large)

#print axioms projected_live_cell
#print axioms projected_row_short

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
