import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCrossedShears
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLevelMultiple
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSquareZeroPatch
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAwayLevel

/-! # A rational change of lattice with prescribed local markings

A single explicit matrix N gives the two maps I − N and I + N.
At the distinguished prime p they differ from the target maps
by changes of basis congruent to I at depth k. Away from p
both maps are congruent to I at every depth dividing D. -/

set_option autoImplicit false
set_option maxHeartbeats 1140000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (zeroMat)
open RationalColumnDenominator (patchFactor subst_patchFactor patchFactor_residue
  patchFactor_multiple patchQuotient_integer)
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat wellFormedRect_scaleMat)
open RationalMatrixValuation (modAt)
open RationalRadicalConjugacy (shear)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q k s D X m : PTm n}

def patchMove (p a k D X m : PTm n) :=
  undoPower p a (scaleMat (natCode (patchFactor p (a+k) D X m m)) X m m) m

ipra_subst patchMove [subst_undoPower,subst_scaleMat,subst_natCode,subst_patchFactor]

theorem patchMove_at (a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hd : Γ ⊢[PRAAx] neg (dvd p D))
    (ix : Γ ⊢[PRAAx] integralRect p X m m)
    (sq : Γ ⊢[PRAAx] matEq (matMul X X m m m) (zeroMat m m) m m) :
    let M := undoPower p a X m
    let N := patchMove p a k D X m
    let I := identityMat m
    let G := matMul (shear M m) (complement N m) m m m
    let F := matMul (shear N m) (complement M m) m m m
    Γ ⊢[PRAAx] matEq (matMul (complement N m) (shear N m) m m m) I m m ⋏
      matEq (matMul (shear N m) (complement N m) m m m) I m m ⋏
      integralRect p G m m ⋏ modAt p k G I m m ⋏
      integralRect p F m m ⋏ modAt p k F I m m := by
  have res := patchFactor_residue hp (le_trans hk (le_add_left k a)) hd ix
  ipra_obtain ⟨l,r,g,f⟩ := square_zero_patch hp ix sq res
  have ii := integralRect_identityMat p m hp
  have v := integral_product_pair hp ii g
  exact ipra_and [l,r,v.andE₁,v.andE₂,integral_product_pair hp ii f]

theorem patchMove_away (a k X m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] prime q) (ne : Γ ⊢[PRAAx] neg (q ≐ p))
    (hd : Γ ⊢[PRAAx] dvd (pw q s) D) :
    let N := patchMove p a k D X m
    Γ ⊢[PRAAx] integralRect q (complement N m) m m ⋏ integralRect q (shear N m) m m ⋏
      modAt q s (complement N m) (identityMat m) m m ⋏
      modAt q s (shear N m) (identityMat m) m m := by
  have nd : Γ ⊢[PRAAx] neg (dvd q p) :=
    .impI (.impE ne.wk (prime_eq_of_dvd hp.wk hq.andE₁.wk Prf.hyp0))
  exact shear_marking hq (wellFormedRect_scaleMat _ _ _ _)
    (undoPower_away a hp hq nd hd (patchQuotient_integer p (a+k) D X m m)
      (patchFactor_multiple p (a+k) D X m m))

#print axioms patchMove_at
#print axioms patchMove_away

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
