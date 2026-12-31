import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalCayleyQuotient
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSplitPatch

/-! # Combining Cayley parameters with zero product modulo a prime

If MN vanishes after reduction, I±(M−N) reduces to (I±M)(I∓N).
The reverse products of the known inverses are initial approximations.
Correct each at the prime to obtain exact rational inverses. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.RationalLocalCayley

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd zeroMat integralRect_matAdd subst_matAdd)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub integralRect_matSub subst_matSub)
open RationalMatrixValuation (modAt correctedInverse subst_correctedInverse eqAt transAt
  rightAt of_equal)
open RationalSlicedFrame (corrected_unimodular)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p M N P Q S T m A B V : PTm n}

theorem unit_of_mod (hp : Γ ⊢[PRAAx] prime p) (i : Γ ⊢[PRAAx] integralRect p A m m)
    (u : Γ ⊢[PRAAx] unimodular p B V m) (e : Γ ⊢[PRAAx] modAt p one A B m m) :
    let W := correctedInverse p A V m m
    Γ ⊢[PRAAx] unimodular p A W m ⋏ modAt p one W V m m := by
  have v := u.andE₂.andE₁
  have a := transAt hp (rightAt hp e v) (eqAt hp u.andE₂.andE₂.andE₁)
  have c := corrected_unimodular hp (le_refl one) i v a
  exact .andI (unimodular_symm _ _ _ _ c.andE₁) c.andE₂

def plusInverse (p X P T m : PTm n) :=
  correctedInverse p (matAdd (identityMat m) X m m) (matMul T P m m m) m m

def minusInverse (p X Q S m : PTm n) :=
  correctedInverse p (matSub (identityMat m) X m m) (matMul S Q m m m) m m

ipra_subst plusInverse [subst_correctedInverse,subst_matAdd,subst_identityMat,subst_matMul]
ipra_subst minusInverse [subst_correctedInverse,subst_matSub,subst_identityMat,subst_matMul]

theorem difference_regular (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] regular p M P Q m) (b : Γ ⊢[PRAAx] regular p N S T m)
    (mn : Γ ⊢[PRAAx] modAt p one (matMul M N m m m) (zeroMat m m) m m) :
    let X := matSub M N m m
    let R := plusInverse p X P T m
    let V := minusInverse p X Q S m
    Γ ⊢[PRAAx] regular p X R V m ⋏ modAt p one R (matMul T P m m m) m m ⋏
      modAt p one V (matMul S Q m m m) m m := by
  intro X R V
  have i := integralRect_identityMat p m hp
  have x := integralRect_matSub hp a.andE₁ b.andE₁
  have l := unimodular_comp _ _ _ _ _ _ hp a.andE₂.andE₁ b.andE₂.andE₂
  have r := unimodular_comp _ _ _ _ _ _ hp a.andE₂.andE₂ b.andE₂.andE₁
  have left := unit_of_mod hp (integralRect_matAdd _ _ _ _ _ hp i x) l
    (of_equal hp (by ipra_mat_expr) mn)
  have right := unit_of_mod hp (integralRect_matSub hp i x) r
    (of_equal hp (by ipra_mat_expr) mn)
  exact .andI (.andI x (.andI left.andE₁ right.andE₁)) (.andI left.andE₂ right.andE₂)

#print axioms unit_of_mod
#print axioms subst_plusInverse
#print axioms subst_minusInverse
#print axioms difference_regular

end LeanProofs.IPRA.Analysis.RationalLocalCayley
