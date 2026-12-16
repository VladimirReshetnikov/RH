import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeStabilizerBit
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMatrixBits

/-! # Compile the catalogue of integral form and scalar residues -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open RationalMatrixAlgebra
open RationalIntegralBlocks (integerRect integer_mul integer_identity)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M q t k i j X : PTm n}

variable {Y Z a b c d G H U V J T h : PTm n}

open RationalMatrixTraceAndProjectors (subst_metricGram)
open RationalIntegralBlocks (subst_integerRect)
open RationalDeterminantPrimeIntegral (subst_integerMatrix)
variable {A B : PTm n}

open RationalSplitColumn (extend extend_integer extend_compose extend_product subst_extend
  respects respects_identity)

open RationalSplitColumn (CosetTable)
variable {K L : PTm n}

open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm bit formula bit_subst bit_nonzero_iff)

open GaussianPolynomialDeterminantTerms (cell)
open RationalSupMetric (denominatorOf)
open RationalSplitColumn.OrbitMap (integerB)

def integerRectB (X q t : PTm n) : BFm n :=
  .all q (.all (Syn.shift t)
    (.eq (denominatorOf (cell (Syn.shift (Syn.shift X)) (var 1) (var 0))) one))

def matchesTypeB (G J H T M q h : PTm n) : BFm n :=
  .and (integerB H q) (.and (integerRectB T q (q*h))
    (.and (.eq (rectKey H q q M) (rectKey G q q M))
      (.eq (rectKey T q (q*h) M) (rectKey J q (q*h) M))))

theorem formula_matchesTypeB (G J H T M q h : PTm n) :
    formula (matchesTypeB G J H T M q h) = matchesType G J H T M q h := rfl

private def sourceTest : BFm 7 :=
  matchesTypeB (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)

def sourceBit (G J H T M q h : PTm n) := bit sourceTest ![G,J,H,T,M,q,h]

ipra_subst sourceBit [bit_subst]

theorem sourceBit_iff (G J H T M q h : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (neg (sourceBit G J H T M q h ≐ zero)) (matchesType G J H T M q h) := by
  have eq := bit_nonzero_iff (Γ := Γ) sourceTest ![G,J,H,T,M,q,h]
  rw [sourceTest,formula_matchesTypeB,subst_matchesType] at eq
  exact eq

#print axioms sourceBit_iff

end LeanProofs.IPRA.Analysis.RationalLatticeBox
