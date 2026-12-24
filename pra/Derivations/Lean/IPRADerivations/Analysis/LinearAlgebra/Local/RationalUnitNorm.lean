import IPRADerivations.Analysis.LinearAlgebra.Local.RationalColumnAdjustment
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalInversePair
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductCode

/-! # Absolute norm and nonvanishing under multiplication by a unit

A right inverse suffices. The two integral norms multiply to one,
and multiplying the associate by the inverse recovers the original
column even if the original column is only rational. -/

set_option autoImplicit false
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockTriangular (matMul_zero_left)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerBasis integerRect wellFormedRect_regRep)
open RationalMatrixAlgebra (matEq matEq_symm matEq_trans table_code matMul_congr_left matMul_congr_right)
open RationalOrthogonalBasis (vecZero)
open RationalPositiveDefiniteEquivalence (vecZero_congr_matEq vecZero_zeroMat matEq_zeroMat_of_vecZero)
open RationalSelectedTests (algMul_assoc)
open RationalStarAlgebraTraceForm (isRatAlg regRep regRep_congr_matEq regRep_zero algMul algCoords_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d a u w X Y : PTm n}

theorem regRep_code (E : PTm n) (eq : Γ ⊢[PRAAx] matEq X Y d one) :
    Γ ⊢[PRAAx] regRep E d X ≐ regRep E d Y :=
  table_code (wellFormedRect_regRep E d X) (wellFormedRect_regRep E d Y)
    (regRep_congr_matEq eq)

theorem norm_congr (E : PTm n) (eq : Γ ⊢[PRAAx] matEq X Y d one) :
    Γ ⊢[PRAAx] norm E d X ≐ norm E d Y := by
  unfold norm
  ipra_congr_app weight [regRep_code E eq, .eqRefl d] using [subst_weight]

theorem norm_of_inverse (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (h : Γ ⊢[PRAAx] inversePair E e d u w) :
    Γ ⊢[PRAAx] norm E d u ≐ one := by
  have both := ipra_chain [norm_product alg base h.andE₁ h.andE₂.andE₁,
    norm_congr E h.andE₂.andE₂, norm_unit alg base ie]
  exact dvd_antisymm (dvd_of_multiple both.eqSymm) (dvd_of_multiple (one_mul _).eqSymm)

theorem norm_associate (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (ia : Γ ⊢[PRAAx] integerRect a d one) (h : Γ ⊢[PRAAx] inversePair E e d u w) :
    Γ ⊢[PRAAx] norm E d (algMul E d a u) ≐ norm E d a :=
  ipra_chain [← norm_product alg base ia h.andE₁,
    congrMul (.eqRefl _) (norm_of_inverse alg base ie h), Common.mul_one_right _]

theorem associate_cancel (alg : Γ ⊢[PRAAx] isRatAlg E e d) (a : PTm n)
    (h : Γ ⊢[PRAAx] inversePair E e d u w) :
    Γ ⊢[PRAAx] matEq (algMul E d (algMul E d a u) w) a d one :=
  ipra_chain matEq_trans [
    algMul_assoc alg a u w,
    matMul_congr_right (regRep E d a) d d one h.andE₂.andE₂,
    algCoords_regRep E e d a alg]

theorem product_zero_left (E Y : PTm n) (hz : Γ ⊢[PRAAx] vecZero X d) :
    Γ ⊢[PRAAx] vecZero (algMul E d X Y) d := by
  have e := matEq_trans (regRep_congr_matEq (E := E) (matEq_zeroMat_of_vecZero hz))
    (regRep_zero E d)
  exact vecZero_congr_matEq (matEq_symm (matEq_trans (matMul_congr_left Y d d one e)
    (matMul_zero_left d d one Y))) (vecZero_zeroMat d)

theorem associate_nonzero (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (h : Γ ⊢[PRAAx] inversePair E e d u w) (live : Γ ⊢[PRAAx] neg (vecZero a d)) :
    Γ ⊢[PRAAx] neg (vecZero (algMul E d a u) d) :=
  .impI (live.wk.impE (vecZero_congr_matEq (associate_cancel alg a h).wk
    (product_zero_left E w Prf.hyp0)))

#print axioms regRep_code
#print axioms norm_congr
#print axioms norm_of_inverse
#print axioms norm_associate
#print axioms associate_cancel
#print axioms product_zero_left
#print axioms associate_nonzero

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
