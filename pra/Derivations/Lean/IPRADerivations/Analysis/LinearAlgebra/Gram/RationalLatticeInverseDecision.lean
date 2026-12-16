import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeInverseSearch
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeInverseProduct

/-! # The modular unit test respects residue equality and composition -/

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

def unitAt (X M q : PTm n) := twoSided X (inverseCandidate X M q) M q

ipra_subst unitAt [subst_twoSided,subst_inverseCandidate]

theorem inverseCandidate_integer (X M q : PTm n) :
    Γ ⊢[PRAAx] integerMatrix (inverseCandidate X M q) q :=
  readRect_integer _ _ _ _

theorem unitAt_id (q : PTm n) (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] unitAt (identityMat q) M q :=
  inverse_of_twoSided hm (integer_identity q) (integer_identity q)
    (twoSided_of_eq hm (integer_identity q) (integer_identity q)
      (matMul_id_left _ q q) (matMul_id_left _ q q))

theorem unitAt_congr (hm : Γ ⊢[PRAAx] le one M)
    (x : Γ ⊢[PRAAx] integerMatrix X q) (y : Γ ⊢[PRAAx] integerMatrix Y q)
    (e : Γ ⊢[PRAAx] rectKey X q q M ≐ rectKey Y q q M)
    (u : Γ ⊢[PRAAx] unitAt X M q) : Γ ⊢[PRAAx] unitAt Y M q := by
  have inv := inverseCandidate_integer (Γ := Γ) X M q
  exact inverse_of_twoSided hm y inv (twoSided_congr hm x inv y inv e.eqSymm (.eqRefl _) u)

theorem unitAt_mul (hm : Γ ⊢[PRAAx] le one M)
    (x : Γ ⊢[PRAAx] integerMatrix X q) (y : Γ ⊢[PRAAx] integerMatrix Y q)
    (u : Γ ⊢[PRAAx] unitAt X M q) (v : Γ ⊢[PRAAx] unitAt Y M q) :
    Γ ⊢[PRAAx] unitAt (matMul X Y q q q) M q := by
  have a := inverseCandidate_integer (Γ := Γ) X M q
  have b := inverseCandidate_integer (Γ := Γ) Y M q
  exact inverse_of_twoSided hm (integer_mul x y) (integer_mul b a) (twoSided_mul hm x a y b u v)

#print axioms unitAt_congr
#print axioms unitAt_mul

end LeanProofs.IPRA.Analysis.RationalLatticeBox
