import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeResidue
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetVolume
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProjectorExpansion

/-! # The quotient after one division by the split prime

For complementary projectors, and for two projectors with disjoint
complements, the quotient of the corresponding shifted product by q
is the identity modulo q. Its determinant is therefore a unit at q. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalResidueProjector

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalCoprimeResidue (prime_multiple unit_of_congruence)
open RationalCosetCode (weight_id)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect integer_identity integral_of_integer solution_integer)
open RationalLocalModuleLength (peDivRect peDivRect_congr_matEq peDivRect_zeroMat
  peDivRect_matAdd peDivRect_matSub peDivRect_matMul_left peDivRect_matMul_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q A D V S m : PTm n}

theorem combined_divisible (hq : Γ ⊢[PRAAx] prime q) (iv : Γ ⊢[PRAAx] integerRect V m m)
    (pa : Γ ⊢[PRAAx] projects q A m) (pd : Γ ⊢[PRAAx] projects q D m)
    (pv : Γ ⊢[PRAAx] projects q V m)
    (sep : Γ ⊢[PRAAx] orthogonal q (complement A m) (complement D m) m)
    (eq : Γ ⊢[PRAAx] matEq (matMul A D m m m) V m m) :
    Γ ⊢[PRAAx] peDivRect q one (offset V (combined q A D m) m) m m := by
  have sum := peDivRect_matAdd hq (peDivRect_matAdd hq pa pd) sep
  have base := prime_multiple hq (dvd_refl q) (integer_identity m)
  exact peDivRect_congr_matEq hq (combined_offset q eq)
    (peDivRect_matAdd hq pv (peDivRect_matMul_right hq (peDivRect_matSub hq base sum)
      (integral_of_integer hq (complement_integer iv))))

theorem factor_residue (hq : Γ ⊢[PRAAx] prime q) (iv : Γ ⊢[PRAAx] integerRect V m m)
    (iS : Γ ⊢[PRAAx] integerRect S m m) (proj : Γ ⊢[PRAAx] projects q V m)
    (off : Γ ⊢[PRAAx] peDivRect q one (offset V S m) m m) :
    Γ ⊢[PRAAx] peDivRect q one (matSub (factor q V S m) (identityMat m) m m) m m := by
  have iw := complement_integer iv
  have iz := solution_integer hq iw iv proj
  have x := peDivRect_matAdd hq (prime_multiple hq (dvd_refl q) iS)
    (peDivRect_matMul_left hq (integral_of_integer hq iz) proj)
  have y := peDivRect_matMul_right hq off (integral_of_integer hq iw)
  exact peDivRect_congr_matEq hq (factor_difference q V S m)
    (peDivRect_matSub hq (peDivRect_matAdd hq x y) (peDivRect_matAdd hq proj proj))

theorem factor_unit (hq : Γ ⊢[PRAAx] prime q) (iv : Γ ⊢[PRAAx] integerRect V m m)
    (iS : Γ ⊢[PRAAx] integerRect S m m) (proj : Γ ⊢[PRAAx] projects q V m)
    (off : Γ ⊢[PRAAx] peDivRect q one (offset V S m) m m) :
    Γ ⊢[PRAAx] neg (dvd q (weight (factor q V S m) m)) := by
  refine unit_of_congruence hq (integral_of_integer hq (factor_integer hq iv iS proj))
    (integral_of_integer hq (integer_identity m)) ?_ (factor_residue hq iv iS proj off)
  ipra_rw [weight_id] using [dvd]
  exact Common.not_dvd_of_lt (le_refl one) hq.andE₁

theorem pair_unit (hq : Γ ⊢[PRAAx] prime q) (iv : Γ ⊢[PRAAx] integerRect V m m)
    (proj : Γ ⊢[PRAAx] projects q V m) :
    Γ ⊢[PRAAx] neg (dvd q (weight (factor q V (identityMat m) m) m)) :=
  factor_unit hq iv (integer_identity m) proj
    (peDivRect_congr_matEq hq (pair_offset V m) (peDivRect_zeroMat _ _ _ _ hq))

#print axioms combined_divisible
#print axioms factor_residue
#print axioms factor_unit
#print axioms pair_unit

end LeanProofs.IPRA.Analysis.RationalResidueProjector
