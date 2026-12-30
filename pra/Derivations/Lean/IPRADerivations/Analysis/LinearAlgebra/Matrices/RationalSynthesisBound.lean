import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSynthesisSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwistedPairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAdjointOperator

/-! # Operator estimates for a weighted assembly and its energy

The bound for B uses the maximum list length and a common
bound for the component maps. Repeated addresses cause no
problem because the proof uses no orthogonality between maps. -/

set_option autoImplicit false
set_option maxHeartbeats 1960000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRowProducts

open_ipra

open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (scalarZero)
open RationalGramPullback (metricGram_congr_matEq)
open RationalLoewnerAndFischer (loewnerLe_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrderLaws (product_nonneg)
open RationalPositiveDefiniteEquivalence (loewnerLe)
open RationalProjectedEnergy (scaled_energy_operator)
open RationalSignedInteger (natCode)
open RationalRepresentationOrder (natCode_nonneg_rat)
open RationalSumOperator (eachBound sum_bound)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h w E : PTm 2}
  {s m x N G H t : PTm n}

def pieceBounds (h w E : PTm 2) (s m x N G H t : PTm n) :=
  lengths h s x N ⋏ eachBound (pieces h w E) N (params m s x) G H m s t

def operatorCap (c N t : PTm n) := multiply c (multiply (natCode (N*N)) t)

theorem synthesis_bound (gs : Γ ⊢[PRAAx] symmetric G m)
    (gp : Γ ⊢[PRAAx] positivePivots G m)
    (b : Γ ⊢[PRAAx] pieceBounds h w E s m x N G H t) :
    Γ ⊢[PRAAx] loewnerLe (metricGram G (synthesis h w E s m x) m s)
      (scaleMat (multiply (natCode (N*N)) t) H s s) s :=
  loewnerLe_congr_matEq (metricGram_congr_matEq (matEq_refl _ _ _)
    (matEq_symm (synthesis_sum w E m b.andE₁))) (matEq_refl _ _ _)
      (sum_bound (le_add_right _ _) (le_add_left _ _) gs gp b.andE₂)

theorem assembly_bound (c : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (ht : Γ ⊢[PRAAx] rationalLE scalarZero t)
    (b : Γ ⊢[PRAAx] pieceBounds h w E s m x N G H t) :
    let U := assembly c G H h w E s m x
    let a := operatorCap c N t
    Γ ⊢[PRAAx] loewnerLe (metricGram G U m m) (scaleMat (multiply a a) G m m) m :=
  scaled_energy_operator c gs gp hs hp (product_nonneg (natCode_nonneg_rat _) ht)
    (synthesis_bound gs gp b)

#print axioms synthesis_bound
#print axioms assembly_bound

end LeanProofs.IPRA.Analysis.RationalRowProducts
