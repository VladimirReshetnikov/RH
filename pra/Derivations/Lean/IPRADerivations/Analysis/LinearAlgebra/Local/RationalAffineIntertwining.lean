import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity

/-! # Affine changes of intertwining relations modulo a prime power

A rational translate of the two actions contributes the same scalar
multiple of the intertwiner. Independent natural multipliers on the
two sides can clear different denominators. No integrality of the
untranslated actions or the intertwiner is required here. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArithmetic (multiply)
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalDivision (rationalEq_refl)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_left matMul_add_right scaleMat_add)
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq
  scaleMat_scaleMat scaleMat_comm)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k m d W U T S D z : PTm n}

theorem translate_intertwining (z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (act : Γ ⊢[PRAAx] modAt p k (matMul W U m m d) (matMul U T m d d) m d) :
    Γ ⊢[PRAAx] modAt p k
      (matMul (matAdd W (scaleMat z (identityMat m) m m) m m) U m m d)
      (matMul U (matAdd T (scaleMat z (identityMat d) d d) d d) m d d) m d := by
  have eq : Γ ⊢[PRAAx] matEq (matMul (scaleMat z (identityMat m) m m) U m m d)
      (matMul U (scaleMat z (identityMat d) d d) m d d) m d :=
    ipra_chain matEq_trans [scaleMat_mul_right _ _ _ _ _ _,
      scaleMat_congr_matEq (rationalEq_refl z)
        (matEq_trans (matMul_id_left U m d) (matEq_symm (matMul_id_right U m d))),
      matEq_symm (scaleMat_mul_left _ _ _ _ _ _)]
  exact transAt hp (eqAt hp (matMul_add_left _ _ _ _ _ _))
    (transAt hp (addAt hp act (eqAt hp eq)) (eqAt hp (matEq_symm (matMul_add_right _ _ _ _ _ _))))

theorem scale_intertwining (r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (act : Γ ⊢[PRAAx] modAt p k (matMul W U m m d) (matMul U T m d d) m d) :
    Γ ⊢[PRAAx] modAt p k (matMul (scaleMat (natCode r) W m m) U m m d)
      (matMul U (scaleMat (natCode r) T d d) m d d) m d :=
  transAt hp (eqAt hp (scaleMat_mul_right _ _ _ _ _ _))
    (transAt hp (scaleAt r hp act) (eqAt hp (matEq_symm (scaleMat_mul_left _ _ _ _ _ _))))

theorem affine_intertwining (r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (act : Γ ⊢[PRAAx] modAt p k (matMul W U m m d) (matMul U T m d d) m d)
    (val : Γ ⊢[PRAAx] matEq S (scaleMat (natCode D)
      (matAdd T (scaleMat z (identityMat d) d d) d d) d d) d d) :
    let Y := matAdd (scaleMat (natCode r) W m m)
      (scaleMat (multiply (natCode r) z) (identityMat m) m m) m m
    Γ ⊢[PRAAx] modAt p k (matMul (scaleMat (natCode D) Y m m) U m m d)
      (matMul U (scaleMat (natCode r) S d d) m d d) m d := by
  intro Y
  have eq : Γ ⊢[PRAAx] matEq (scaleMat (natCode r)
      (matAdd W (scaleMat z (identityMat m) m m) m m) m m) Y m m :=
    matEq_trans (scaleMat_add _ _ _ _ _)
      (matAdd_congr_matEq (matEq_refl _ _ _) (scaleMat_scaleMat _ _ _ _ _))
  have right := matEq_trans (scaleMat_comm (natCode D) (natCode r) _ d d)
    (scaleMat_congr_matEq (rationalEq_refl (natCode r)) (matEq_symm val))
  have both := scale_intertwining D hp (scale_intertwining r hp (translate_intertwining z hp act))
  refine transAt hp (eqAt hp (matMul_congr_left U m m d ?_))
    (transAt hp both (eqAt hp (matMul_congr_right U m d d right)))
  exact scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm eq)

#print axioms translate_intertwining
#print axioms scale_intertwining
#print axioms affine_intertwining

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
