import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTransposeSquare

/-! Use the bounded digit test to switch off every matrix entry
belonging to an invalid word. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr)
open RationalIntegerNormalization (normalize)
open RationalFiniteFubini (subst_row subst_column)
open TerminalJetChain (column_pair pairing pushes pullback_at adjoint_scale covariant)
open TerminalJetChain (pulls value_eq)
open TerminalFillingTraceLabelCounts (traceHeightSum degreeCounts)
open TerminalJetDivisibility (coordinates factorialTerms coefficient)
open TerminalFillingKronecker (totalDegree)
open GaussianRationalHorner (qzero)
open RationalSupMetric (rowDenominator)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (multiply_zero_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem fits_of_end (Q D X i : PTm n) (h : Γ ⊢[PRAAx] firstBadSite Q D X i ≐ Q) :
    Γ ⊢[PRAAx] tupleFits Q D X i := by
  unfold tupleFits
  ipra_enter [hs] with [h] using [subst_firstBadSite,subst_digit,subst_tupleLocalSize]
  ipra_cases (lt_or_le (digit (Syn.shift D) (Syn.shift i) (var 0))
    (tupleLocalSize (Syn.shift X) (var 0))) as [ok,bad] with [hs,h]
  · exact ok
  · exact le_lt_absurd _ (le_congr (.eqRefl _) h.eqSymm (le_refl _))
      (first_bad_site_found _ _ _ _ _ hs bad)

def guardWord (Q D X : PTm 1) (K : PTm 3) : PTm 3 :=
  sel (eqb (firstBadSite (inst1 Q (var 2)) (inst1 D (var 2)) (inst1 X (var 2)) (var 0))
    (inst1 Q (var 2))) K scalarZero

theorem guard_word_at (Q D X : PTm 1) (K : PTm 3) (i j x : PTm n) :
    inst3 (guardWord Q D X K) i j x =
      sel (eqb (firstBadSite (inst1 Q x) (inst1 D x) (inst1 X x) i) (inst1 Q x))
        (inst3 K i j x) scalarZero := by
  simp only [guardWord,inst3,sel,subst_firstBadSite,subst_inst1,subst_scalarZero,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    PTm.subst_add,PTm.subst_mul,one,subst_eqb,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero]

theorem padding_scalar : Γ ⊢[PRAAx] pairT (pairT zero zero) zero ≐ (scalarZero : PTm n) :=
  (RationalGaussianRealPart.scalar_zero_integer.eqTrans
    (congrPairT (congrPairT (le_refl zero) (le_refl zero)) (.eqRefl _))).eqSymm

#print axioms fits_of_end
#print axioms guard_word_at
#print axioms padding_scalar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
