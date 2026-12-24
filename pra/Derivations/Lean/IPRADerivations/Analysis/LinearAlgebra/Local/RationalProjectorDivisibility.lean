import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProjectorWeight

/-! # Divisibility of pair and triple products of shifted squares

The factorization by q has an integral quotient as soon as the
product projector is idempotent modulo q. The identity can be
inserted on either side of the first factor to form a triple. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalResidueProjector

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalCoprimeResidue (prime_multiple)
open RationalIntegralBlocks (integerRect integer_identity)
open RationalLocalInversion (scaleMat)
open RationalLocalModuleLength (peDivRect_congr_matEq peDivRect_zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_self)
open RationalMatrixValuation (actsLeft_id)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q A B D V m : PTm n}

theorem pair_divisible (hq : Γ ⊢[PRAAx] prime q)
    (iv : Γ ⊢[PRAAx] integerRect V m m) (proj : Γ ⊢[PRAAx] projects q V m) :
    Γ ⊢[PRAAx] orthogonal q (shiftedSquare q V m) (shiftedSquare q (complement V m) m) m :=
  peDivRect_congr_matEq hq (shift_product V (identityMat m) m hq)
    (prime_multiple hq (dvd_refl q) (factor_integer hq iv (integer_identity m) proj))

theorem triple_divisible (hq : Γ ⊢[PRAAx] prime q)
    (ia : Γ ⊢[PRAAx] integerRect A m m) (id : Γ ⊢[PRAAx] integerRect D m m)
    (iv : Γ ⊢[PRAAx] integerRect V m m) (pv : Γ ⊢[PRAAx] projects q V m)
    (comm : Γ ⊢[PRAAx] matEq (matMul D A m m m) (matMul A D m m m) m m)
    (eq : Γ ⊢[PRAAx] matEq (matMul A D m m m) V m m) :
    Γ ⊢[PRAAx] orthogonal q (matMul (shiftedSquare q A m) (shiftedSquare q D m) m m m)
      (shiftedSquare q (complement V m) m) m :=
  peDivRect_congr_matEq hq (triple_product hq comm eq)
    (prime_multiple hq (dvd_refl q) (factor_integer hq iv (combined_integer q ia id) pv))

theorem orthogonal_insert_left (hq : Γ ⊢[PRAAx] prime q)
    (h : Γ ⊢[PRAAx] orthogonal q A B m) :
    Γ ⊢[PRAAx] orthogonal q (matMul (identityMat m) A m m m) B m :=
  peDivRect_congr_matEq hq (matMul_congr_left B m m m (matMul_id_left A m m)) h

theorem orthogonal_insert_right (hq : Γ ⊢[PRAAx] prime q)
    (h : Γ ⊢[PRAAx] orthogonal q A B m) :
    Γ ⊢[PRAAx] orthogonal q (matMul A (identityMat m) m m m) B m :=
  peDivRect_congr_matEq hq (matMul_congr_left B m m m (matMul_id_right A m m)) h

theorem projects_identity (m : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] projects q (identityMat m) m :=
  peDivRect_congr_matEq hq (matEq_trans (matMul_id_right (complement (identityMat m) m) m m)
    (matSub_self _ _ _)) (peDivRect_zeroMat q one m m hq)

theorem orthogonal_complement_identity (A m : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] orthogonal q A (complement (identityMat m) m) m :=
  kills_complement hq (actsLeft_id one A m m hq)

theorem orthogonal_prime_identity (m : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] orthogonal q (scaleMat (natCode q) (identityMat m) m m) (identityMat m) m :=
  peDivRect_congr_matEq hq (matMul_id_right _ _ _)
    (prime_multiple hq (dvd_refl q) (integer_identity m))

#print axioms pair_divisible
#print axioms triple_divisible
#print axioms orthogonal_insert_left
#print axioms orthogonal_insert_right
#print axioms projects_identity
#print axioms orthogonal_complement_identity
#print axioms orthogonal_prime_identity

end LeanProofs.IPRA.Analysis.RationalResidueProjector
