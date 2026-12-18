import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclotomicUnits
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockSchur

/-!
# Reading the actual radius of a lower root in the top lattice

On one cyclotomic block the determinant formula for Z−I recovers
the exact finite gauge 1/φ(p^(h+1)) at every lower level h≤H.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open Polynomials.Valuations
open RationalBlockSchur (determinant_zeroMat)
open RationalCyclicAction (gridNode grid_radius)
open RationalDeterminantPrimeIntegral (determinant_integral)
open RationalDivision (rationalEq_trans)
open RationalLocalModuleLength (natVal_eq_value)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (not_nonzero_of_rationalEq_zero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p W m d X U H h : PTm n}

namespace RationalLatticeDivisibility

theorem finite_of_determinant (a : Γ ⊢[PRAAx] valid p W m d)
    (hm : Γ ⊢[PRAAx] le one m) (x : Γ ⊢[PRAAx] integralRect p X m m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant X m)) :
    Γ ⊢[PRAAx] valIsFin (gauge p W m d X) := by
  ipra_cases gauge_measured a x as [inf,fin] with [hm,nz]
  · exact not_nonzero_of_rationalEq_zero (rationalEq_trans
      (determinant_congr_matEq _ _ _ inf.andE₂) (determinant_zeroMat m hm)) nz
  · exact valIsFin_of_valLE_fin fin.andE₁.andE₁ (valFin_isFin _ _)

#print axioms finite_of_determinant

end RationalLatticeDivisibility

namespace RationalCyclotomicLattice

theorem node_localValue (i : PTm n) (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ pred p*pw p H) (hh : Γ ⊢[PRAAx] le h H) :
    Γ ⊢[PRAAx] valEq (localValue p U m H (gridNode (restrict U m p H h) m p i))
      (valFin one (pred p*pw p h)) := by
  have a := valid_of_action hp t
  have hm := le_congr (.eqRefl one) dim.eqSymm a.andE₂.andE₁
  have s := restrict_action hp t hh
  have d := grid_radius i hp s.andE₂.andE₁ s.andE₂.andE₂
  have x := node_integral i hp s
  have f := RationalLatticeDivisibility.finite_of_determinant a hm x d.andE₁
  have e := localValue_determinant hp t dim (restricted_node_commutes _ _ _ _ _ _) x f
  have y := natVal_eq_value _ _ hp (determinant_integral _ _ _ hp
    (integralMatrix_of_integralRect x)) d.andE₁
  refine valEq_trans e.andE₂ (valEq_valFin _ _ _ _ hm (valid_of_action hp s).andE₂.andE₁ ?_)
  ipra_lc 𝔞 (pred p*pw p h)*ZT.toZ_eq y + ZT.toZ_eq d.andE₂

#print axioms node_localValue

end RationalCyclotomicLattice

end LeanProofs.IPRA.Analysis
