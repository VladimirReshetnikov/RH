import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectRight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectRestore

/-! # Two-sided inverses over matrix residue keys -/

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

def unitProduct (X Y M q : PTm n) :=
  rectKey (matMul X Y q q q) q q M ≐ rectKey (identityMat q) q q M

def twoSided (X Y M q : PTm n) := unitProduct X Y M q ⋏ unitProduct Y X M q

ipra_subst unitProduct [subst_rectKey,subst_matMul,subst_identityMat]
ipra_subst twoSided [subst_unitProduct]

theorem twoSided_of_eq (hm : Γ ⊢[PRAAx] le one M)
    (x : Γ ⊢[PRAAx] integerMatrix X q) (y : Γ ⊢[PRAAx] integerMatrix Y q)
    (l : Γ ⊢[PRAAx] matEq (matMul X Y q q q) (identityMat q) q q)
    (r : Γ ⊢[PRAAx] matEq (matMul Y X q q q) (identityMat q) q q) :
    Γ ⊢[PRAAx] twoSided X Y M q :=
  .andI (rectKey_congr hm (integer_mul x y) (integer_identity q) l)
    (rectKey_congr hm (integer_mul y x) (integer_identity q) r)

theorem twoSided_congr (hm : Γ ⊢[PRAAx] le one M)
    (x : Γ ⊢[PRAAx] integerMatrix X q) (y : Γ ⊢[PRAAx] integerMatrix Y q)
    (u : Γ ⊢[PRAAx] integerMatrix U q) (v : Γ ⊢[PRAAx] integerMatrix V q)
    (a : Γ ⊢[PRAAx] rectKey U q q M ≐ rectKey X q q M)
    (b : Γ ⊢[PRAAx] rectKey V q q M ≐ rectKey Y q q M)
    (e : Γ ⊢[PRAAx] twoSided X Y M q) : Γ ⊢[PRAAx] twoSided U V M q :=
  .andI ((rectKey_product hm u x v y a b).eqTrans e.andE₁)
    ((rectKey_product hm v y u x b a).eqTrans e.andE₂)

#print axioms twoSided_congr

end LeanProofs.IPRA.Analysis.RationalLatticeBox
