import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockShiftCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommutingBasis
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRadicalShift

/-! # The radical table defines a commutative rational algebra

Each basis matrix shifts the blocks and acts through a coefficient
operator. These shifts commute, and the first standard vector is a
right unit. The commuting basis criterion gives associativity and
the left unit without any irreducibility hypothesis. -/

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_positive)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open RationalMatrixAlgebra (subst_matEq subst_matMul)
open RationalStarAlgebraTraceForm (isAlgComm isCommRatAlg stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P N d : PTm n}

theorem multiplication_comm (A : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hP : Γ ⊢[PRAAx] le one P) (dim : Γ ⊢[PRAAx] d ≐ N * phi P) :
    Γ ⊢[PRAAx] isAlgComm (multiplication N P A d) d := by
  unfold isAlgComm
  ipra_enter [hi,hk] with [hN,hP,dim] using
    [subst_matEq,subst_matMul,subst_entry,subst_multiplication,phi]
  ipra_scope [_,_] sh _
  exact RationalBlockShift.commute dim hN (phi_positive hP)
    (basis_shift (sh A) hP dim hi) (basis_shift (sh A) hP dim hk)
    (op_commute _ _ hP) (op_commute _ _ hP) (op_commute _ _ hP)

theorem algebra (A : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hP : Γ ⊢[PRAAx] le one P) (dim : Γ ⊢[PRAAx] d ≐ N * phi P) :
    Γ ⊢[PRAAx] isCommRatAlg (multiplication N P A d) (stdCol d zero) d :=
  RationalCommutingBasis.algebra (right_unit A hP dim) (multiplication_comm A hN hP dim)

theorem cyclotomic_algebra (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] isCommRatAlg (multiplication one P zero (phi P)) (stdCol (phi P) zero) (phi P) :=
  algebra zero (le_refl one) hP (one_mul _).eqSymm

#print axioms multiplication_comm
#print axioms algebra
#print axioms cyclotomic_algebra

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
