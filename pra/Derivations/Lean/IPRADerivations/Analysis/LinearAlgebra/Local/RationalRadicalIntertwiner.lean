import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntertwinerClearing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRadicalPowerDescent
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalQuotient
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalCongruence

/-! # Integrality of regular operators preserving a full lattice

A conjugacy to a locally integral operation bounds the denominators
of all powers. Descending along a radical generator removes that
denominator. The lattice basis need only be invertible over the
rationals. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalCyclicAction (subst_power)
open RationalDivision (reciprocal)
open RationalLocalInversion (clearMatExp subst_clearMatExp)
open RationalLocalQuotient (quotient recover quotient_of_multiple)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_mul_right wellFormedRect_scaleMat)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (isCommRatAlg inRegAlg inRegAlg_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a T m e Y B C X : PTm n}

theorem intertwiner_bound (hp : Γ ⊢[PRAAx] prime p)
    (s : Γ ⊢[PRAAx] isCommRatAlg E a m) (r : Γ ⊢[PRAAx] radicalAt p E a T m)
    (t : Γ ⊢[PRAAx] inRegAlg E a m T) (nil : Γ ⊢[PRAAx] nilpotentAt p T m e)
    (reg : Γ ⊢[PRAAx] inRegAlg E a m Y) (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (ix : Γ ⊢[PRAAx] integralRect p X m m)
    (inter : Γ ⊢[PRAAx] matEq (matMul Y B m m m) (matMul B X m m m) m m)
    (inv : Γ ⊢[PRAAx] matEq (matMul B C m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] bound p Y m m (ZT.ofNat zero) := by
  refine (power_descent (clearMatExp p C m m * e) hp s r t nil.andE₁ reg).impE ?_
  unfold clearedPowers
  ipra_enter [hj] with [hp,nil,ib,ix,inter,inv] using [subst_prime,subst_nilpotentAt,
    subst_integralRect,subst_matMul,subst_matEq,subst_identityMat,subst_power,subst_clearMatExp]
  exact intertwiner_clears (var 0) hp nil ib ix inter inv

theorem quotient_intertwiner {M : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (s : Γ ⊢[PRAAx] isCommRatAlg E a m) (r : Γ ⊢[PRAAx] radicalAt p E a T m)
    (t : Γ ⊢[PRAAx] inRegAlg E a m T) (nil : Γ ⊢[PRAAx] nilpotentAt p T m e)
    (reg : Γ ⊢[PRAAx] inRegAlg E a m Y) (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (ix : Γ ⊢[PRAAx] integralRect p X m m)
    (pos : Γ ⊢[PRAAx] le one M)
    (inter : Γ ⊢[PRAAx] matEq (matMul (scaleMat (natCode M) B m m) X m m m) (matMul Y B m m m) m m)
    (inv : Γ ⊢[PRAAx] matEq (matMul B C m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] integralRect p (quotient M Y m) m m := by
  have eq := matEq_trans (matEq_symm (scaleMat_mul_right (natCode M) B X m m m)) inter
  have link := matEq_trans (scaleMat_mul_right (reciprocal (natCode M)) Y B m m m)
    (quotient_of_multiple M _ _ _ pos eq)
  have b := intertwiner_bound hp s r t nil (inRegAlg_scale _ reg) ib ix link inv
  exact integral_of_bound hp (wellFormedRect_scaleMat _ _ _ _) b

theorem scaled_intertwiner (hp : Γ ⊢[PRAAx] prime p)
    (s : Γ ⊢[PRAAx] isCommRatAlg E a m) (r : Γ ⊢[PRAAx] radicalAt p E a T m)
    (t : Γ ⊢[PRAAx] inRegAlg E a m T) (nil : Γ ⊢[PRAAx] nilpotentAt p T m e)
    (reg : Γ ⊢[PRAAx] inRegAlg E a m Y) (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (ix : Γ ⊢[PRAAx] integralRect p X m m)
    (inter : Γ ⊢[PRAAx] matEq (matMul (scaleMat (natCode p) B m m) X m m m) (matMul Y B m m m) m m)
    (inv : Γ ⊢[PRAAx] matEq (matMul B C m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] bound p Y m m (ZT.ofNat one) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have u := quotient_intertwiner hp s r t nil reg ib ix pos inter inv
  have v := scaled_bound one hp u
  ipra_rw [pPow_code,Common.pw_one] at v using [subst_bound,subst_scaleMat,subst_natCode]
  exact of_equal hp (matEq_symm (recover p Y m pos)) v

#print axioms intertwiner_bound
#print axioms quotient_intertwiner
#print axioms scaled_intertwiner

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
