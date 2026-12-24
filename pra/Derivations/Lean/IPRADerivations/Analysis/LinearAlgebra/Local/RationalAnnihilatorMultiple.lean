import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectQuotient
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealClosure
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealKernelTest
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraExpressions

/-! # Multiples of an annihilator modulo m

If ZX = mY with X and Y in A and T = ZU + mW, then TX = m(UY + WX)
with UY + WX in A. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
set_option maxHeartbeats 1800000
open RationalBlockTriangular (matAdd)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect integer_add)
open RationalLatticeBox (rectKey rectKey_quotient)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A m X Z T U W : PTm n}

theorem kernel_of_multiple (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (iz : Γ ⊢[PRAAx] integerRect Z d one)
    (hm : Γ ⊢[PRAAx] le one m) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (mx : Γ ⊢[PRAAx] latticeMem (idealKernel E A d Z m) d X)
    (it : Γ ⊢[PRAAx] integerRect T d one) (iu : Γ ⊢[PRAAx] integerRect U d one)
    (iw : Γ ⊢[PRAAx] integerRect W d one)
    (eq : Γ ⊢[PRAAx] matEq T
      (matAdd (algMul E d Z U) (scaleMat (natCode m) W d one) d one) d one) :
    Γ ⊢[PRAAx] latticeMem (idealKernel E A d T m) d X := by
  ipra_rcases kernel_image ord a iz hm ix mx as ⟨ma,iy,my,zx⟩
  have c := ord.andE₁.andE₁
  have base := ord.andE₂.andE₁
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have iuy := integer_product base iu iy
  have iwx := integer_product base iw ix
  have sum := ideal_add a.andE₁ a.andE₂.andE₁ hd iuy (ideal_left ord a iu iy my)
    iwx (ideal_left ord a iw ix ma)
  refine kernel_member ord a it hm ix ma (integer_add iuy iwx) sum ?_
  ipra_alg_expr c with [eq,zx]
  linear_combination RationalAlgebraQuotient.view c X * eq + RationalAlgebraQuotient.view c U * zx

theorem kernel_congr_multiple (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (iz : Γ ⊢[PRAAx] integerRect Z d one)
    (hm : Γ ⊢[PRAAx] le one m) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (mx : Γ ⊢[PRAAx] latticeMem (idealKernel E A d Z m) d X)
    (it : Γ ⊢[PRAAx] integerRect T d one) (iu : Γ ⊢[PRAAx] integerRect U d one)
    (eq : Γ ⊢[PRAAx] rectKey T d one m ≐ rectKey (algMul E d Z U) d one m) :
    Γ ⊢[PRAAx] latticeMem (idealKernel E A d T m) d X := by
  have q := rectKey_quotient hm it (integer_product ord.andE₂.andE₁ iz iu) eq
  refine kernel_of_multiple ord a iz hm ix mx it iu q.andE₁ ?_
  have c := ord.andE₁.andE₁
  have diff := q.andE₂
  ipra_alg_expr c with [diff]
  linear_combination diff

#print axioms kernel_of_multiple
#print axioms kernel_congr_multiple

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
