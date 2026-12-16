import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeSourceInverse
import IPRADerivations.Foundations.BoundedRetention

/-! # Compile the four modular stabilizer tests to one bit -/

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

def stabilizesB (G J Z X M q t h : PTm n) : BFm n :=
  .and (twoSidedB X (inverseCandidate X M q) M q)
    (.and (.eq (rectKey (matMul X Z q q t) q t M) (rectKey Z q t M))
      (.and (.eq (rectKey (metricGram G X q q) q q M) (rectKey G q q M))
        (.eq (rectKey (matMul X J q q (q*h)) q (q*h) M)
          (rectKey (extend J X q q q h) q (q*h) M))))

theorem formula_stabilizesB (G J Z X M q t h : PTm n) :
    formula (stabilizesB G J Z X M q t h) = stabilizes G J Z X M q t h := rfl

private def test : BFm 8 :=
  stabilizesB (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)

def stabilizerBit (G J Z X M q t h : PTm n) := bit test ![G,J,Z,X,M,q,t,h]

ipra_subst stabilizerBit [bit_subst]

theorem stabilizerBit_iff (G J Z X M q t h : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (neg (stabilizerBit G J Z X M q t h ≐ zero)) (stabilizes G J Z X M q t h) := by
  have eq := bit_nonzero_iff (Γ := Γ) test ![G,J,Z,X,M,q,t,h]
  rw [test,formula_stabilizesB,subst_stabilizes] at eq
  exact eq

#print axioms stabilizerBit_iff

end LeanProofs.IPRA.Analysis.RationalLatticeBox
