import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectGram

/-! # Isometries of a form modulo a level -/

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

open RationalLiftChainExchange (metricGram_right_factor metricGram_id_basis)

def preservesForm (G X M q : PTm n) :=
  rectKey (metricGram G X q q) q q M ≐ rectKey G q q M

ipra_subst preservesForm [subst_rectKey,subst_metricGram]

theorem preservesForm_id (hm : Γ ⊢[PRAAx] le one M) (g : Γ ⊢[PRAAx] integerMatrix G q) :
    Γ ⊢[PRAAx] preservesForm G (identityMat q) M q :=
  rectKey_congr hm (gram_integral g (integer_identity q)) g (metricGram_id_basis G q)

theorem preservesForm_mul (hm : Γ ⊢[PRAAx] le one M) (g : Γ ⊢[PRAAx] integerMatrix G q)
    (x : Γ ⊢[PRAAx] integerMatrix X q) (y : Γ ⊢[PRAAx] integerMatrix Y q)
    (p : Γ ⊢[PRAAx] preservesForm G X M q) (r : Γ ⊢[PRAAx] preservesForm G Y M q) :
    Γ ⊢[PRAAx] preservesForm G (matMul X Y q q q) M q := by
  have e := rectKey_congr hm (gram_integral g (integer_mul x y)) (gram_integral (gram_integral g x) y)
    (metricGram_right_factor G X Y q q q)
  exact e.eqTrans ((rectKey_gram hm (gram_integral g x) g y y p (.eqRefl _)).eqTrans r)

theorem preservesForm_of_transport (hm : Γ ⊢[PRAAx] le one M)
    (g : Γ ⊢[PRAAx] integerMatrix G q) (a : Γ ⊢[PRAAx] integerMatrix A q)
    (b : Γ ⊢[PRAAx] integerMatrix B q) (x : Γ ⊢[PRAAx] integerMatrix X q)
    (l : Γ ⊢[PRAAx] rectKey A q q M ≐ rectKey G q q M)
    (r : Γ ⊢[PRAAx] rectKey B q q M ≐ rectKey G q q M)
    (e : Γ ⊢[PRAAx] matEq (metricGram A X q q) B q q) :
    Γ ⊢[PRAAx] preservesForm G X M q :=
  (rectKey_gram hm g a x x l.eqSymm (.eqRefl _)).eqTrans
    ((rectKey_congr hm (gram_integral a x) b e).eqTrans r)

#print axioms preservesForm_mul
#print axioms preservesForm_of_transport

end LeanProofs.IPRA.Analysis.RationalLatticeBox
