import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormScaling
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitResidueNorm

/-! # A certificate for separating the two factors of the modulus power

X and Y solve the two multiplication congruences. If XY = mG with
G congruent to the unit modulo m, their norms multiply to m^d times
a factor coprime to m^d. No ideal basis enters the certificate. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalIntegralBlocks (integerBasis integerRect subst_integerRect)
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (isRatAlg algMul subst_algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E e d D A B T S R m H I J L X Y U V G W : PTm n}

def kernelNormPair (E e d T S m X Y U V G W : PTm n) :=
  integerRect X d one ⋏ integerRect Y d one ⋏ integerRect U d one ⋏
  integerRect V d one ⋏ integerRect G d one ⋏ integerRect W d one ⋏
  matEq (algMul E d T X) (scaleMat (natCode m) U d one) d one ⋏
  matEq (algMul E d S Y) (scaleMat (natCode m) V d one) d one ⋏
  matEq (algMul E d X Y) (scaleMat (natCode m) G d one) d one ⋏
  matEq G (matAdd e (scaleMat (natCode m) W d one) d one) d one

ipra_subst kernelNormPair [subst_integerRect,subst_matEq,subst_algMul,
  subst_matAdd,subst_scaleMat,subst_natCode]

theorem paired_norms (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (hm : Γ ⊢[PRAAx] le one m) (p : Γ ⊢[PRAAx] kernelNormPair E e d T S m X Y U V G W) :
    Γ ⊢[PRAAx] (norm E d X * norm E d Y ≐ pw m d * norm E d G) ⋏
      (gcd (pw m d) (norm E d G) ≐ one) := by
  unfold kernelNormPair at p
  ipra_rcases p as ⟨ix,iy,_,_,ig,iw,_,_,xy,unit⟩
  exact .andI ((norm_product alg base ix iy).eqTrans (norm_scale base ig xy))
    (norm_coprime_power d alg base ie hm ig iw unit)

#print axioms subst_kernelNormPair
#print axioms paired_norms

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
