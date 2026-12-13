import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartExact
import IPRADerivations.Core.SumTactics

/-! The discrepancy at every shift has denominator at most the
product of the denominators of the recovered coefficients. This
product depends only on the original solver output, so the accuracy
can be fixed before producing any additional integer traces. -/

set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalSupMetric (numeratorOf)
open TerminalNewtonPrefix (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}


open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup W W_lookup weight_upper)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul qadd qzero)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalPowerAlgebra (power_add qmul_commutative)
open GaussianRationalReciprocal (power bound_congr bounded_product_one_right)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianEmbedding (embed embed_congr)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)
open TerminalGeneratorCoefficients (column small coefficient_at)
open TerminalGeneratorHankel (images close power_at)
open TerminalGeneratorResidual (prediction)
open TerminalIndexedMatrix (mul)
open TerminalTraceGenerator (pure powers)
open TerminalTraceRecovery (trace subst_trace modulus subst_modulus)
open TerminalTraceSamples (total)

open RationalIntegerNormalization (normalize normalize_denominator divisor_positive)
open RationalSupMetric (denominatorOf)
open RationalArgmin (denominator_positive)
open GaussianRationalRowSpan (columnData)
open RationalRowSpanGaussianEmbedding (columnBody column_body_at)
open GaussianPolynomialMultiplicationMatrix (slot)
open RationalArithmetic (select)
open RationalGaussianEmbedding (scalarOne)

def scalarBody : PTm 2 :=
  select (eqb (var 0) (sndT (var 1)))
    (entry (fstT (var 1)) (slot (sndT (var 1)) (var 0))) scalarOne

def spacing (P m : PTm n) := RationalFiniteSum.denominator scalarBody (succ m) (pairT P m)

ipra_subst spacing

private theorem reduced (u : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le (denominatorOf (normalize u D)) D :=
  le_congr (normalize_denominator u D hD).eqSymm (.eqRefl _) (Division.quo_le_self (divisor_positive u D hD))

private theorem integral_factor (a z : PTm n) (h : Γ ⊢[PRAAx] denominatorOf a ≐ one) :
    Γ ⊢[PRAAx] le (denominatorOf (RationalArithmetic.multiply a z)) (denominatorOf z) :=
  le_congr (.eqRefl _) ((congrMul h (.eqRefl _)).eqTrans (one_mul _))
    (reduced _ _ (RationalArithmetic.product_denominator_positive a z))

private theorem scalar_at (T m j : PTm n) :
    Γ ⊢[PRAAx] inst2 scalarBody j (pairT (modulus T m) m) ≐ relation T m j := by
  unfold relation
  ipra_eval [scalarBody]

private theorem spacing_factor (T m t i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] le (denominatorOf (RationalFiniteSum.term columnBody j
      (columnData (monicColumn T m) (entry (window T m t) i) zero)))
      (denominatorOf (RationalFiniteSum.term scalarBody j (pairT (modulus T m) m))) := by
  have h := window_at T m t i j hi (by ipra_le sl hj)
  have k := (coefficient_cell T m j hj).eqTrans ((relation_at T m j).eqTrans
    (scalar_at T m j).eqSymm)
  have e := (column_body_at (monicColumn T m) (entry (window T m t) i) zero j).eqTrans
    (RationalAlgebra.multiply_congr h k)
  refine le_congr (congrSucc (congrSnd e.eqSymm)) (.eqRefl _) (integral_factor _ _ ?_)
  exact congrSucc (snd_pair _ _)

theorem discrepancy_denominator (T m t i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] le (denominatorOf (discrepancy T m t i)) (spacing (modulus T m) m) := by
  let x := columnData (monicColumn T m) (entry (window T m t) i) zero
  have u := lookup (window T m t) (monicColumn T m) m (succ m) one i zero hi (le_refl one)
  refine le_congr (congrSucc (congrSnd u.eqSymm)) (.eqRefl _) (le_trans
    (reduced _ _ (RationalFiniteSum.denominator_positive columnBody (succ m) x)) ?_)
  refine SumTactics.prod_le_params (RationalFiniteSum.denominatorBody columnBody)
    (RationalFiniteSum.denominatorBody scalarBody) x (pairT (modulus T m) m) (succ m) ?_
  unfold x
  ipra_enter [hj] with [hi]
  exact spacing_factor _ _ _ _ _ hi hj

#print axioms discrepancy_denominator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
