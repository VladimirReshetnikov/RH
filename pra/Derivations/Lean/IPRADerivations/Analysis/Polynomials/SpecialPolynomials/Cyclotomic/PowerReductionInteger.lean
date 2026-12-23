import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.PowerReduction
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicExactDegree
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianIntegerCell
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNumeratorReading

/-! The embedded cyclotomic tail coefficients are signed integers. Subtracting a
product of two such integers preserves the signed integer interpretation. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialMonicCompanion (monicValues)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qnegative qsub)
open GaussianIntegerCell (integral_of_isIntCell isIntCell_embed integral_qnegative)
open RationalGaussianEmbedding (embed scalarZero)
open RationalSupMetric (denominatorOf)
open SourceCoefficientReductionIntegerReading (integral_add integral_mul integral_congr)
open SpreadNeighborIntegral (integer)
open CyclotomicProgramTable (cyclotomicRow)
open CyclotomicRowsIntegerCompanion (integer_row_at)
open CyclotomicRowsIntegerScalars (integer_entry_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r : PTm n}

theorem transport {x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ y) (h : Γ ⊢[PRAAx] integer y) :
    Γ ⊢[PRAAx] integer x := integral_congr e.eqSymm h

theorem embedded {x : PTm n} (h : Γ ⊢[PRAAx] denominatorOf x ≐ one) :
    Γ ⊢[PRAAx] integer (embed x) :=
  integral_of_isIntCell (isIntCell_embed h)

theorem tail (hq : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] lt r (phi q)) :
    Γ ⊢[PRAAx] integer (entry (monicValues (modulus q) (phi q) (embed scalarZero)) (succ r)) := by
  have h := SpreadNeighborOrderEvaluation.change_count
    (CyclotomicExactDegree.cyclotomic_degree_phi q hq) (CyclotomicProgramTable.cyclotomic_row_integer q)
  exact transport ((GaussianPolynomialMonicCompanion.monic_tail _ _ _ _ hr).eqTrans
    (CyclotomicRowsEulerRows.single_row_value (cyclotomicRow q) _ _ _ hr))
    (embedded (integer_entry_at _ _ _ (integer_row_at _ _ _ _ h hr) (le_refl _)))

theorem difference {x y z : PTm n} (a : Γ ⊢[PRAAx] integer x)
    (b : Γ ⊢[PRAAx] integer y) (c : Γ ⊢[PRAAx] integer z) :
    Γ ⊢[PRAAx] integer (qsub x (qmul y z)) :=
  integral_add x (qnegative (qmul y z)) a (integral_qnegative (integral_mul y z b c))

#print axioms tail
#print axioms difference

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
