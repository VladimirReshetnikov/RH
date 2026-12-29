import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearEffect
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalChartLinear
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalChartQuadratic

/-! # Combining two prescribed changes of an action

Each chart carries its own local action and shear. Their images may
leave a common complement untouched. The row relations are used at
full precision for the quadratic term, while the linear term only
needs the relations at depth a+k. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt subst_modAt lowerAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k s t m b d B C F D K J L Y Z R S : PTm n}

def disjointCharts (p B C F D m b d : PTm n) :=
  integralRect p B m b ⋏ integralRect p C b m ⋏ integralRect p F m d ⋏ integralRect p D d m ⋏
  matEq (matMul C B b m b) (identityMat b) b b ⋏ matEq (matMul D F d m d) (identityMat d) d d ⋏
  matEq (matMul C F b m d) (zeroMat b d) b d ⋏ matEq (matMul D B d m b) (zeroMat d b) d b

ipra_subst disjointCharts [subst_integralRect,subst_matEq,subst_matMul,subst_identityMat,subst_zeroMat]

def chartAction (p s K J B C m b : PTm n) :=
  modAt p s (matMul K B m m b) (matMul B J m b b) m b ⋏
  modAt p s (matMul C K b m m) (matMul J C b b m) b m

ipra_subst chartAction [subst_modAt,subst_matMul]

theorem chartAction.lower (le : Γ ⊢[PRAAx] le t s) (h : Γ ⊢[PRAAx] chartAction p s K J B C m b) :
    Γ ⊢[PRAAx] chartAction p t K J B C m b :=
  .andI (lowerAt le h.andE₁) (lowerAt le h.andE₂)

theorem shearEffect.combine (hp : Γ ⊢[PRAAx] prime p)
    (charts : Γ ⊢[PRAAx] disjointCharts p B C F D m b d)
    (j : Γ ⊢[PRAAx] chartAction p (a+(a+k)) K J B C m b)
    (l : Γ ⊢[PRAAx] chartAction p (a+(a+k)) K L F D m d)
    (y : Γ ⊢[PRAAx] shearEffect p a k J Y R b)
    (z : Γ ⊢[PRAAx] shearEffect p a k L Z S d) :
    Γ ⊢[PRAAx] shearEffect p a k K (chartSum B C F D Y Z m b d)
      (chartSum B C F D R S m b d) m := by
  unfold disjointCharts at charts
  unfold shearEffect at y z ⊢
  ipra_obtain ⟨ib,ic,iF,iD,cb,df,cf,db⟩ := charts
  ipra_obtain ⟨iy,ir,yy,jy,smallY⟩ := y
  ipra_obtain ⟨iz,is,zz,lz,smallZ⟩ := z
  ipra_obtain ⟨ix,sq,_,_⟩ := disjoint_charts hp ib ic iF iD iy iz cb df cf db yy zz
  have j' := chartAction.lower (le_add_left (a+k) a) j
  have l' := chartAction.lower (le_add_left (a+k) a) l
  exact ipra_and [ix,chartSum_integral hp ib ic iF iD ir is,sq,
    chartSum_linear hp ib ic iF iD iy iz ir is j'.andE₁ j'.andE₂ l'.andE₁ l'.andE₂ jy lz,
    chartSum_quadratic hp ib ic iF iD iy iz cb df cf db j.andE₂ l.andE₂ smallY smallZ]

#print axioms chartAction.lower
#print axioms shearEffect.combine

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
