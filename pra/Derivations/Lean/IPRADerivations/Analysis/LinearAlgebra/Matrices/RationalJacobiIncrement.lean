import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalJacobiRotation
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRelativeAverages
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalPositiveRemainder

/-! # Potential increase for a computed Jacobi pivot

A threshold test on p² supplies the positivity needed to construct
the rotation. The new diagonal potential exceeds the old potential
plus the threshold. For the threshold 1/Q² the same code works for
every positive Q. -/

set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalJacobi

open_ipra
open GaussianRationalMetric (squaredTolerance)
open GaussianRationalRelativeNormAlgebra (tolerance_nonneg)
open RationalArgmin (rationalLE transitive eq_le)
open RationalArithmetic (add)
open RationalDivision (positive subtract)
open RationalGaussianEmbedding (scalarZero)
open RationalOrderLaws (positive_or_nonpositive positive_of_gap)
open RationalScalarRing

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b p t Q : PTm n}

def nextSpread (a b p : PTm n) :=
  let c := cosine (subtract a b) p
  let s := sine (subtract a b) p
  spread (firstDiag a b p c s) (secondDiag a b p c s)

ipra_subst nextSpread [subst_spread,subst_firstDiag,subst_secondDiag,subst_cosine,subst_sine]

theorem pivot_positive (ht : Γ ⊢[PRAAx] rationalLE scalarZero t)
    (large : Γ ⊢[PRAAx] neg (rationalLE (sq p) t)) : Γ ⊢[PRAAx] positive (sq p) := by
  ipra_cases (positive_or_nonpositive (sq p)) as [pos,le] with [ht,large]
  · exact pos
  · exact .botE _ (large.impE (transitive le ht))

theorem computed_gain (a b : PTm n) (hp : Γ ⊢[PRAAx] positive (sq p)) :
    Γ ⊢[PRAAx] rationalLE (add (spread a b) (sq p)) (nextSpread a b p) := by
  have r := step (subtract a b) hp
  exact spread_gain (energy_preserved a b p r.andE₁) r.andE₂

theorem strict_gain {x y z : PTm n} (gain : Γ ⊢[PRAAx] rationalLE (add x z) y)
    (large : Γ ⊢[PRAAx] neg (rationalLE z t)) :
    Γ ⊢[PRAAx] positive (subtract y (add x t)) := by
  apply positive_of_gap (X := y) (Y := add x t)
  · apply eq_le
    apply derive
    ipra_scalar_norm
    ring
  · refine .impI (large.wk.impE ?_)
    apply deriveLE
    have le := nonnegDiff (transitive gain.wk (Prf.hyp0 (φ := rationalLE y (add x t))))
    ipra_scalar_norm at le
    convert le using 1
    ring

theorem computed_increment (a b : PTm n) (ht : Γ ⊢[PRAAx] rationalLE scalarZero t)
    (large : Γ ⊢[PRAAx] neg (rationalLE (sq p) t)) :
    Γ ⊢[PRAAx] positive (subtract (nextSpread a b p) (add (spread a b) t)) :=
  strict_gain (computed_gain a b (pivot_positive ht large)) large

theorem jacobi_increment (a b : PTm n) (hq : Γ ⊢[PRAAx] le one Q)
    (large : Γ ⊢[PRAAx] neg (rationalLE (sq p) (squaredTolerance one Q))) :
    Γ ⊢[PRAAx] positive (subtract (nextSpread a b p) (add (spread a b) (squaredTolerance one Q))) :=
  computed_increment a b (tolerance_nonneg one hq) large

#print axioms subst_nextSpread
#print axioms pivot_positive
#print axioms computed_gain
#print axioms strict_gain
#print axioms computed_increment
#print axioms jacobi_increment

end LeanProofs.IPRA.Analysis.RationalJacobi
