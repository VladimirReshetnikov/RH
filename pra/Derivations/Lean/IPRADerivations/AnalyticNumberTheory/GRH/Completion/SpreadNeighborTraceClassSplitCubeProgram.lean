import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeChart

/-! At every prime of the split progression, a computed binary chart
is invertible to three digits and its two columns are isotropic to three digits. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_zero natural_point_one
  natural_point_add natural_point_mul)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadNeighborSplitWeak (liftTable lift_at natural_chart subst_liftTable)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedPAdicIntegrality
open SpreadCodedMatrixAlgebra
open SpreadNeighborOrdinaryBlock (block block00 block01 block10 block11 lt_two_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

def basisCube (p q : PTm n) := columns (alphaCube p q) (betaCube p q) (pred (cube p))
def dualCube (p q : PTm n) := rows (alphaCube p q) (betaCube p q) (pred (cube p)) (invRoot p q)

ipra_subst basisCube [subst_columns, subst_alphaCube, subst_betaCube, subst_cube]
ipra_subst dualCube [subst_rows, subst_alphaCube, subst_betaCube, subst_cube, subst_invRoot]

theorem cube_power (p : PTm n) : Γ ⊢[PRAAx] cube p ≐ pw p (succ two) := by
  unfold cube
  ipra_rw [pw_succ p two, pw_succ p one, pw_succ p zero, pw_zero]
  ipra_ring

theorem binary_inverse (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le one q)
    (a : Γ ⊢[PRAAx] rem p (progression q) ≐ one) :
    Γ ⊢[PRAAx] matDivisible p (succ two)
      (matSub (rightMap (basisCube p q) (dualCube p q) two two two) (matId two) two two) two two :=
  inverse_chart hp (cube_pos hp) (cube_power p) (cube_inverse hp hq a)

theorem binary_diagonal (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le one q)
    (a : Γ ⊢[PRAAx] rem p (progression q) ≐ one) :
    let G := pull block (basisCube p q) two
    Γ ⊢[PRAAx] qDivisible p (succ two) (cell G zero zero) ⋏
      qDivisible p (succ two) (cell G one one) := by
  have h := cube_isotropic hp hq a
  let A := alphaCube p q
  let B := betaCube p q
  let T := pred (cube p)
  have u := cube_pos hp
  exact .andI
    (qDivisible_congr _ _ (binary_norm lo (four00 A B T T) (four10 A B T T)).eqSymm
      (value_zero hp u (cube_power p) h.andE₁))
    (qDivisible_congr _ _ (binary_norm hi (four01 A B T T) (four11 A B T T)).eqSymm
      (value_zero hp u (cube_power p) h.andE₂))

#print axioms binary_inverse
#print axioms binary_diagonal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
