import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDeterminantValuation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeSimple
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeIteration
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDuality
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeGauge
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedDifference

/-!
# A nonzero residue in the commutant is a unit

Let W have determinant valuation one and W^d vanish modulo p.
If X commutes with W and is not divisible by W, write I=A W+B X.
Iteration gives I=A^d W^d + C X. The second summand is congruent
to I modulo p, so both its factors have unit determinant.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.RationalLatticeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd)
open RationalCyclicAction (commutes power power_integral)
open RationalDeterminantPrimeFloor (integral_nonnegative)
open RationalLocalDuality (peDivRect_det_unimodular)
open RationalLocalModuleLength (isModLattice subModLattice peDivRect peDivRect_congr_matEq
  peDivRect_matMul_left peDivRect_matNeg)
open RationalDeterminantValuation (det_val_split_mul)
open private matSub_anti from
  IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalTiltingDescent
open RationalMatrixAlgebra
open RationalMatrixAverages (sub_of_sum)
open RationalMatrixTraceAndProjectors (matSub)
open RationalMatrixValuation (nilpotentAt divide_integral)
open RationalPrimeValuation (value nonzero)
open RationalPrimeValuationOrder (zle_antisymm)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m A B C W X d : PTm n}

private theorem near_identity (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] integralRect p B m m) (a : Γ ⊢[PRAAx] peDivRect p one A m m)
    (e : Γ ⊢[PRAAx] matEq (matAdd A B m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] nonzero (determinant B m) ⋏ ZT.eq (value p (determinant B m)) (ZT.ofNat zero) := by
  have u := unimodular_det_unit _ _ _ _ hp (unimodular_identity p m hp)
  have s : Γ ⊢[PRAAx] peDivRect p one (matSub B (identityMat m) m m) m m :=
    peDivRect_congr_matEq hp (matSub_anti _ _ _ _)
      (peDivRect_matNeg hp (peDivRect_congr_matEq hp (matEq_symm (sub_of_sum e)) a))
  have h := peDivRect_det_unimodular _ _ _ _ _ hp b (integralRect_identityMat _ _ hp) u.andE₁
    (by ipra_zle sl (le_refl zero) with -ZT.toZ_eq u.andE₂) s
  refine .andI h.andE₂.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq h.andE₂.andE₂.andE₁,ZT.toZ_eq u.andE₂]

theorem right_unit (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] integralRect p C m m) (x : Γ ⊢[PRAAx] integralRect p X m m)
    (u : Γ ⊢[PRAAx] nonzero (determinant (matMul C X m m m) m) ⋏
      ZT.eq (value p (determinant (matMul C X m m m) m)) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] nonzero (determinant X m) ⋏ ZT.eq (value p (determinant X m)) (ZT.ofNat zero) := by
  have e := det_val_split_mul hp (matEq_refl _ _ _) u.andE₁
  have a := integral_nonnegative _ _ _ hp (integralMatrix_of_integralRect c)
  have b := integral_nonnegative _ _ _ hp (integralMatrix_of_integralRect x)
  refine .andI e.andE₂.andE₁ (zle_antisymm ?_ b)
  ipra_zle zsl a with ZT.toZ_eq e.andE₂.andE₂ - ZT.toZ_eq u.andE₂

theorem residue_unit (hp : Γ ⊢[PRAAx] prime p) (w : Γ ⊢[PRAAx] isModLattice p W m one)
    (small : Γ ⊢[PRAAx] ZT.eq (value p (determinant W m)) (ZT.ofNat one))
    (nil : Γ ⊢[PRAAx] nilpotentAt p W m d) (c : Γ ⊢[PRAAx] commutes X W m)
    (x : Γ ⊢[PRAAx] integralRect p X m m) (out : Γ ⊢[PRAAx] neg (subModLattice p X W m)) :
    Γ ⊢[PRAAx] nonzero (determinant X m) ⋏ ZT.eq (value p (determinant X m)) (ZT.ofNat zero) := by
  have f := simple_span hp w small x out
  have s := series_integral d hp f.andE₁ f.andE₂.andE₁ w.andE₁
  have u := peDivRect_matMul_left hp (power_integral _ _ _ d hp f.andE₁) (divide_integral hp nil.andE₂)
  exact right_unit hp s x (near_identity hp (integralRect_matMul _ _ _ _ _ _ hp s x) u
    (iterate_span d c f.andE₂.andE₂))

#print axioms right_unit
#print axioms residue_unit

end LeanProofs.IPRA.Analysis.RationalLatticeDivisibility
