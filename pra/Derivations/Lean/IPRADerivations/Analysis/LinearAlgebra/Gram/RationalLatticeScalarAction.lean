import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectExtension

/-! # Commutation with an integral scalar action modulo a level -/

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

def preservesAction (J X M q h : PTm n) :=
  rectKey (matMul X J q q (q*h)) q (q*h) M ≐ rectKey (extend J X q q q h) q (q*h) M

ipra_subst preservesAction [subst_rectKey,subst_matMul,subst_extend]

theorem preservesAction_id (hm : Γ ⊢[PRAAx] le one M) (j : Γ ⊢[PRAAx] integerRect J q (q*h)) :
    Γ ⊢[PRAAx] preservesAction J (identityMat q) M q h :=
  rectKey_congr hm (integer_mul (integer_identity q) j) (extend_integer h j (integer_identity q))
    (respects_identity J q h)

theorem preservesAction_mul (hm : Γ ⊢[PRAAx] le one M) (j : Γ ⊢[PRAAx] integerRect J q (q*h))
    (x : Γ ⊢[PRAAx] integerMatrix X q) (y : Γ ⊢[PRAAx] integerMatrix Y q)
    (p : Γ ⊢[PRAAx] preservesAction J X M q h) (r : Γ ⊢[PRAAx] preservesAction J Y M q h) :
    Γ ⊢[PRAAx] preservesAction J (matMul X Y q q q) M q h := by
  have a := rectKey_congr hm (integer_mul (integer_mul x y) j) (integer_mul x (integer_mul y j))
    (matMul_assoc X Y J q q q (q*h))
  have b := rectKey_mul_left hm x (integer_mul y j) (extend_integer h j y) r
  have c := rectKey_congr hm (integer_mul x (extend_integer h j y))
    (extend_integer h (integer_mul x j) y) (extend_compose X J Y q q q q h)
  have d := rectKey_extend hm (integer_mul x j) (extend_integer h j x) y y p (.eqRefl _)
  have e := rectKey_congr hm (extend_integer h (extend_integer h j x) y)
    (extend_integer h j (integer_mul x y)) (extend_product J X Y q q q q h)
  exact a.eqTrans (b.eqTrans (c.eqTrans (d.eqTrans e)))

theorem preservesAction_of_transport (hm : Γ ⊢[PRAAx] le one M)
    (j : Γ ⊢[PRAAx] integerRect J q (q*h)) (a : Γ ⊢[PRAAx] integerRect A q (q*h))
    (b : Γ ⊢[PRAAx] integerRect B q (q*h)) (x : Γ ⊢[PRAAx] integerMatrix X q)
    (l : Γ ⊢[PRAAx] rectKey A q (q*h) M ≐ rectKey J q (q*h) M)
    (r : Γ ⊢[PRAAx] rectKey B q (q*h) M ≐ rectKey J q (q*h) M)
    (e : Γ ⊢[PRAAx] respects A B X q h) :
    Γ ⊢[PRAAx] preservesAction J X M q h :=
  (rectKey_mul_left hm x j b r.eqSymm).eqTrans
    ((rectKey_congr hm (integer_mul x b) (extend_integer h a x) e).eqTrans
      (rectKey_extend hm a j x x l (.eqRefl _)))

#print axioms preservesAction_mul
#print axioms preservesAction_of_transport

end LeanProofs.IPRA.Analysis.RationalLatticeBox
