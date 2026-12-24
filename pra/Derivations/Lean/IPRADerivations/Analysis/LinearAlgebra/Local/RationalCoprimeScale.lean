import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeSeparation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderKernelTest
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraExpressions

/-! # Cancelling a coprime scale in an integral order

Write the unit as C A + V with T V = m W. Then C T = m Y gives
T = m (Y A + W), with integral quotient. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalAlgebraQuotient (view)
open RationalBorderScale (border)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect integer_add)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D C m T Y : PTm n}

private theorem cancel_split {A V W : PTm n} (ord : Γ ⊢[PRAAx] orderData E e d D)
    (it : Γ ⊢[PRAAx] integerRect T d one) (hm : Γ ⊢[PRAAx] le one m)
    (eq : Γ ⊢[PRAAx] matEq (scaleMat (natCode C) T d one) (scaleMat (natCode m) Y d one) d one)
    (sep : Γ ⊢[PRAAx] separates E e d Y C T m (scaleMat (natCode C) A d one) V
      (algMul E d Y A) W) :
    Γ ⊢[PRAAx] latticeMem (border m d) d T := by
  unfold separates at sep
  ipra_rcases sep as ⟨_,_,ir,iw,split,_,tv⟩
  have o := order_ideal ord
  have i := integer_add ir iw
  refine member_of_scale o.andE₁ o.andE₂.andE₁ hm ord.andE₂.andE₂.andE₂.andE₂
    it i (order_member ord i) ?_
  have c := ord.andE₁.andE₁
  ipra_alg_expr c with [eq,split,tv]
  linear_combination view c A * eq + tv - view c T * split

theorem coprime_scale (ord : Γ ⊢[PRAAx] orderData E e d D)
    (it : Γ ⊢[PRAAx] integerRect T d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (hm : Γ ⊢[PRAAx] le two m) (cop : Γ ⊢[PRAAx] gcd C m ≐ one)
    (eq : Γ ⊢[PRAAx] matEq (scaleMat (natCode C) T d one) (scaleMat (natCode m) Y d one) d one) :
    Γ ⊢[PRAAx] latticeMem (border m d) d T :=
  cancel_split ord it (le_of_lt hm) eq (coprime_separation ord iy it hm cop)

#print axioms coprime_scale

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
