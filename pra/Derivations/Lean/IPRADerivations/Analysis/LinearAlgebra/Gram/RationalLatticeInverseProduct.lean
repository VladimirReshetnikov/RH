import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeModularInverse

/-! # Multiply modular inverse pairs in opposite orders -/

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

theorem unitProduct_mul (hm : Γ ⊢[PRAAx] le one M)
    (x : Γ ⊢[PRAAx] integerMatrix X q) (a : Γ ⊢[PRAAx] integerMatrix A q)
    (y : Γ ⊢[PRAAx] integerMatrix Y q) (b : Γ ⊢[PRAAx] integerMatrix B q)
    (e : Γ ⊢[PRAAx] unitProduct X A M q) (f : Γ ⊢[PRAAx] unitProduct Y B M q) :
    Γ ⊢[PRAAx] unitProduct (matMul X Y q q q) (matMul B A q q q) M q := by
  have h₁ := rectKey_congr hm (integer_mul (integer_mul x y) (integer_mul b a))
    (integer_mul x (integer_mul y (integer_mul b a))) (matMul_assoc X Y _ q q q q)
  have h₂ := rectKey_congr hm (integer_mul y (integer_mul b a))
    (integer_mul (integer_mul y b) a) (matEq_symm (matMul_assoc Y B A q q q q))
  have h₃ := rectKey_mul_right hm (integer_mul y b) (integer_identity q) a f
  have h₄ := rectKey_congr hm (integer_mul (integer_identity q) a) a (matMul_id_left A q q)
  exact h₁.eqTrans ((rectKey_mul_left hm x (integer_mul y (integer_mul b a)) a
    (h₂.eqTrans (h₃.eqTrans h₄))).eqTrans e)

theorem twoSided_mul (hm : Γ ⊢[PRAAx] le one M)
    (x : Γ ⊢[PRAAx] integerMatrix X q) (a : Γ ⊢[PRAAx] integerMatrix A q)
    (y : Γ ⊢[PRAAx] integerMatrix Y q) (b : Γ ⊢[PRAAx] integerMatrix B q)
    (e : Γ ⊢[PRAAx] twoSided X A M q) (f : Γ ⊢[PRAAx] twoSided Y B M q) :
    Γ ⊢[PRAAx] twoSided (matMul X Y q q q) (matMul B A q q q) M q :=
  .andI (unitProduct_mul hm x a y b e.andE₁ f.andE₁)
    (unitProduct_mul hm b y a x f.andE₂ e.andE₂)

#print axioms twoSided_mul

end LeanProofs.IPRA.Analysis.RationalLatticeBox
