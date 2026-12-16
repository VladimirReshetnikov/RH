import IPRADerivations.Combinatorics.WeightedTests.SpreadPairAllowance
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalScaledPairSquare
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHilbertSchmidtBound
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairAllocation

/-! # An integer allowance for the pairing of two matrix terms

A bound on each squared norm and a bound on the product of the
two gauges suffice. The factor used to clear the pair denominator
also clears the fourth-power comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
  (costFactor allowance square_allowance member_pair_le cell_of_member)
open RationalMetricTraceInequalities (hsInner hsNormSq hsNormSq_nonneg hs_cauchy_schwarz)
open RationalSymmetricFactorization (symmetric positivePivots)
open GaussianRationalSyntheticBounds (natCode natCode_order)
open RationalArithmetic (multiply)
open RationalArgmin (rationalLE transitive)
open RationalClearedSums (scaled_pair_square splitMass)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H A B s P d e R G F u v t c O Q g : PTm n}

theorem inner_allowance {K m : PTm n}
    (ks : Γ ⊢[PRAAx] symmetric K m) (kp : Γ ⊢[PRAAx] positivePivots K m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (Q : PTm n) (mask : Γ ⊢[PRAAx] le g one) (clear : Γ ⊢[PRAAx] c ≐ costFactor v P d e * O)
    (gain : Γ ⊢[PRAAx] le (d * e * (d * e)) (R * R * (G * F)))
    (hG : Γ ⊢[PRAAx] le one (v * P * G)) (hF : Γ ⊢[PRAAx] le one (v * P * F))
    (ha : Γ ⊢[PRAAx] rationalLE (multiply (natCode (v * P * G)) (hsNormSq K H A m s))
      (natCode (t * u)))
    (hb : Γ ⊢[PRAAx] rationalLE (multiply (natCode (v * P * F)) (hsNormSq K H B m s))
      (natCode (t * u))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (g * (c * Q))) (hsInner K H A B m s))
      (natCode (allowance O Q R t u)) :=
  scaled_pair_square (hsNormSq_nonneg K H A m s ks kp hs hp)
    (hsNormSq_nonneg K H B m s ks kp hs hp) (hs_cauchy_schwarz K H A B m s ks kp hs hp)
    ha hb hG hF (square_allowance Q t u mask clear gain)

theorem assigned_member {out link L U W : PTm 2} {p N i j k m a b z l y : PTm n}
    (hi : Γ ⊢[PRAAx] lt p N)
    (ho : Γ ⊢[PRAAx] inst2 out p z ≐ i) (hj : Γ ⊢[PRAAx] inst2 link p l ≐ j)
    (hk : Γ ⊢[PRAAx] inst2 L p a ≐ k) (hm : Γ ⊢[PRAAx] inst2 U p b ≐ m)
    (weight : Γ ⊢[PRAAx] inst2 W p y ≐ allowance O Q R t u)
    (h : Γ ⊢[PRAAx] rationalLE (multiply (natCode (g * (c * Q))) (hsInner H H A B s s))
      (natCode (allowance O Q R t u))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (g * (c * Q))) (hsInner H H A B s s))
      (natCode (splitMass L U (available out link W) N k m a b (address i j z l y))) := by
  have eq := (cell_of_member _ _ hj).eqTrans ((cell_of_member _ _ ho).eqTrans weight)
  exact transitive h (natCode_order _ _ (le_congr eq (.eqRefl _)
    (member_pair_le _ _ hi hk hm)))

#print axioms inner_allowance
#print axioms assigned_member

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
