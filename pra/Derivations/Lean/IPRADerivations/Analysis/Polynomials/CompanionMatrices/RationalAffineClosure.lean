import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalIntegerRows
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianIntegerCell
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianIntegralResidue
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! # Integral affine rows from a signed scalar reading

An integral reading constrains the normalized scalar. Multiplication
already normalizes its arguments, so the affine output has denominator
one in every cell even if the original multiplier was unreduced. -/

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CyclotomicRowsIntegerCompanion (integerRows integer_row_at subst_integerRows)
open CyclotomicRowsIntegerScalars (integer_entry_at denominator_congr)
open RationalArithmetic (recode subst_recode)
open RationalGaussianEmbedding (embed embed_canonical scalarZero)
open RationalSupMetric (denominatorOf)
open SourceCoefficientReductionIntegerReading (integral)
open SpreadNeighborIntegralResidue (holds)
open SpreadNeighborOrderEvaluation (integral_affine)
open TerminalVacuumCyclotomicAffineRows (affineRows affine_entry subst_affineRows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A G H m q a : PTm n}

theorem integer_recode_of_embed (h : Γ ⊢[PRAAx] integral (embed A)) :
    Γ ⊢[PRAAx] denominatorOf (recode A) ≐ one :=
  (denominator_congr (fst_pair (recode A) scalarZero)).eqSymm.eqTrans
    (GaussianIntegerCell.isIntCell_of_integral (embed_canonical A) h).andE₁

theorem affine_recode_entry (G H A m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (entry (affineRows G H A m) i) zero ≐
      entry (entry (affineRows G H (recode A) m) i) zero :=
  (affine_entry G H A m i hi).eqTrans
    ((RationalAlgebra.add_congr (.eqRefl _) (RationalDivision.multiply_recode_left A _).eqSymm).eqTrans
      (affine_entry G H (recode A) m i hi).eqSymm)

theorem integer_affine_of_recode (g : Γ ⊢[PRAAx] integerRows G m zero)
    (h : Γ ⊢[PRAAx] integerRows H m zero) (d : Γ ⊢[PRAAx] denominatorOf (recode A) ≐ one) :
    Γ ⊢[PRAAx] integerRows (affineRows G H A m) m zero := by
  have normalized := integral_affine G H (recode A) m g h d
  unfold integerRows
  ipra_enter [hi] with [normalized] using [subst_integerRows,subst_affineRows,subst_recode]
  exact integer_singleton ((denominator_congr (affine_recode_entry _ _ _ _ _ hi)).eqTrans
    (integer_entry_at _ _ _ (integer_row_at _ _ _ _ normalized hi) (le_refl _)))

theorem integer_affine_of_holds (g : Γ ⊢[PRAAx] integerRows G m zero)
    (h : Γ ⊢[PRAAx] integerRows H m zero) (scale : Γ ⊢[PRAAx] holds (embed A) q a) :
    Γ ⊢[PRAAx] integerRows (affineRows G H A m) m zero :=
  integer_affine_of_recode g h (integer_recode_of_embed scale.andE₁)

#print axioms integer_affine_of_recode
#print axioms integer_affine_of_holds

end LeanProofs.IPRA.Analysis.RationalMonicAction
