import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalCayleyQuotient
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalScalarUnit

/-! # Two regular Cayley transforms for a local unit

At a prime p > 2m+1 select a nonzero residue u for which A+uI and
I+uI are both invertible. In the two charts the transforms are
A(uI)⁻¹ and uI. Their product is exactly A over the rationals,
including when A+I itself is singular. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 54000

namespace LeanProofs.IPRA.Analysis.RationalLocalCayley

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd matNeg integralRect_matNeg wellFormedRect_matAdd matAdd_comm matAdd_congr_matEq
  subst_matAdd subst_matNeg)
open RationalDivision (reciprocal subst_reciprocal)
open RationalLocalEigenvalueCount (scalarOfNat goodUnitPair charMat exists_good_unit_pair
  unimodular_scalar unimodular_double subst_scalarOfNat subst_goodUnitPair subst_charMat)
open RationalLocalInversion (localSmithInv subst_localSmithInv)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matNeg_neg)
open RationalMatrixScaling (scaleMat subst_scaleMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A V B W H K L m : PTm n}

def pair (p A V B W H K L m : PTm n) :=
  let I := identityMat m
  let X := parameter A B K m
  let Y := parameter B I L m
  let Q := sideInverse A B W H m
  let S := sideInverse B I I H m
  regular p X (sideInverse A B V H m) Q m ⋏
    regular p Y (sideInverse B I W H m) S m ⋏
    matEq (matMul (transform X Q m) (transform Y S m) m m m) A m m

ipra_subst pair [subst_identityMat,subst_parameter,subst_sideInverse,subst_regular,
  subst_transform,subst_matEq,subst_matMul]

theorem pair_of_sums (hp : Γ ⊢[PRAAx] prime p)
    (half : Γ ⊢[PRAAx] unimodular p (matAdd (identityMat m) (identityMat m) m m) H m)
    (a : Γ ⊢[PRAAx] unimodular p A V m) (b : Γ ⊢[PRAAx] unimodular p B W m)
    (c : Γ ⊢[PRAAx] unimodular p (matAdd A B m m) K m)
    (d : Γ ⊢[PRAAx] unimodular p (matAdd B (identityMat m) m m) L m) :
    Γ ⊢[PRAAx] pair p A V B W H K L m := by
  refine ipra_and [parameter_regular hp half a b c,
    parameter_regular hp half b (unimodular_identity _ _ hp) d, ?_]
  refine matEq_trans (matEq_matMul (transform_parameter W half c)
    (transform_parameter (identityMat m) half d)) ?_
  ipra_mat_mul [b.andE₂.andE₂.andE₂]

def pivot (p A m : PTm n) :=
  goodUnitPair p (matNeg A m m) (matNeg (identityMat m) m m) m

def scalar (u m : PTm n) := scaleMat (scalarOfNat u) (identityMat m) m m
def inverseScalar (u m : PTm n) := scaleMat (reciprocal (scalarOfNat u)) (identityMat m) m m

def shiftInv (p u A m : PTm n) := localSmithInv p (charMat u (matNeg A m m) m) m

ipra_subst pivot [subst_goodUnitPair,subst_matNeg,subst_identityMat]
ipra_subst scalar [subst_scaleMat,subst_scalarOfNat,subst_identityMat]
ipra_subst inverseScalar [subst_scaleMat,subst_reciprocal,subst_scalarOfNat,subst_identityMat]
ipra_subst shiftInv [subst_localSmithInv,subst_charMat,subst_matNeg]

def factored (p A V m : PTm n) :=
  let u := pivot p A m
  pair p A V (scalar u m) (inverseScalar u m) (inverseScalar two m)
    (shiftInv p u A m) (shiftInv p u (identityMat m) m) m

ipra_subst factored [subst_pair,subst_pivot,subst_scalar,subst_inverseScalar,
  subst_shiftInv,subst_identityMat]

theorem two_transforms (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] lt two p)
    (room : Γ ⊢[PRAAx] lt (two*m+one) p) (a : Γ ⊢[PRAAx] unimodular p A V m) :
    Γ ⊢[PRAAx] factored p A V m := by
  unfold factored
  have choice := exists_good_unit_pair p (matNeg A m m) (matNeg (identityMat m) m m) m hp
    (integralRect_matNeg _ _ _ _ hp a.andE₁)
    (integralRect_matNeg _ _ _ _ hp (integralRect_identityMat p m hp)) room
  ipra_rcases choice as ⟨lo,hi,_,_,c,d⟩
  refine pair_of_sums hp (unimodular_double m hp odd) a (unimodular_scalar m hp lo hi) ?_ ?_
  · refine unimodular_congr _ _ _ _ _ _ hp (wellFormedRect_matAdd _ _ _ _)
      (wellFormedRect_matMul _ _ _ _ _) ?_ (matEq_refl _ _ _) c
    exact matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matNeg_neg _ _ _))
      (matAdd_comm _ _ _ _)
  · refine unimodular_congr _ _ _ _ _ _ hp (wellFormedRect_matAdd _ _ _ _)
      (wellFormedRect_matMul _ _ _ _ _) ?_ (matEq_refl _ _ _) d
    exact matAdd_congr_matEq (matEq_refl _ _ _) (matNeg_neg _ _ _)

#print axioms subst_pair
#print axioms pair_of_sums
#print axioms subst_pivot
#print axioms subst_scalar
#print axioms subst_inverseScalar
#print axioms subst_shiftInv
#print axioms subst_factored
#print axioms two_transforms

end LeanProofs.IPRA.Analysis.RationalLocalCayley
