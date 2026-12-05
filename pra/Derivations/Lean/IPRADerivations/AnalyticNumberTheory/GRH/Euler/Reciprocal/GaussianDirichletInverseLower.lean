import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalWeightedApartness
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalInverseQuadraticAlgebra
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! Extract a lower norm bound for a finite Dirichlet head from its
approximate signed inverse and an upper bound for that inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianDirichletInverseLower

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded bounded_to_cleared distanceBounded qsub)
open GaussianRationalHorner (positive_product qmul qadd qmul_represents)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalLowerBounds (lower lower_from_representation lower_to_cleared)
open GaussianRationalSyntheticDivision (qone qsub_congr)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr)
open ComplexLogarithmRemainder (normSq normSq_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A bounded right factor transfers a lower norm bound on the product
back to its original left factor. -/
theorem left_factor (q r A B C : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hC : Γ ⊢[PRAAx] le one C)
    (h : Γ ⊢[PRAAx] lower (qmul q r) A B) (hr : Γ ⊢[PRAAx] bounded r C one) :
    Γ ⊢[PRAAx] lower q A (B*C) := by
  let e := rawDen q
  let f := rawDen r
  let a := rawGaussian q
  let b := rawGaussian r
  have he := raw_den_positive (Γ := Γ) q
  have hf := raw_den_positive (Γ := Γ) r
  have product := lower_to_cleared _ _ (e*f) A B (positive_product _ _ he hf) hB
    (qmul_represents _ _ _ _ _ _ he hf (raw_represents q) (raw_represents r)) h
  have bd := bounded_to_cleared r b f C one hf (le_refl one) (raw_represents r) hr
  have sq : Γ ⊢[PRAAx] le (normSq b) (C*C*(f*f)) := le_congr (by ipra_ring) (.eqRefl _) bd
  have expr := natEq (normSq_mul (Γ := Γ) a b)
  have together : Γ ⊢[PRAAx] le ((f*f)*(A*A*(e*e))) ((B*B*normSq a)*normSq b) :=
    le_congr (by ipra_ring) (by apply deriveNat; ipra_simps; rw [expr]; ring) product
  apply lower_from_representation q a e A (B*C) he (positive_product _ _ hB hC) (raw_represents q)
  apply Common.mul_cancel_le (positive_product f f hf hf)
  exact le_congr (.eqRefl _) (by ipra_ring) (le_trans together (mul_le_mul_left (B*B*normSq a) sq))

/-- The positive and negative hyperbolic products differ by one up to
an eighth. Replacing both by their rectangles costs another eighth. -/
theorem signed_unit (L P N H J C : PTm n)
    (hC : Γ ⊢[PRAAx] le one C) (hinv : Γ ⊢[PRAAx] bounded (qsub P N) C one)
    (hp : Γ ⊢[PRAAx] distanceBounded (qmul P L) H one (num 16))
    (hn : Γ ⊢[PRAAx] distanceBounded (qmul N L) J one (num 16))
    (hunit : Γ ⊢[PRAAx] distanceBounded H (qadd J qone) one (num 8)) :
    Γ ⊢[PRAAx] lower L one (num 4*C) := by
  have h16 : Γ ⊢[PRAAx] le one (num 16) := Common.one_le_succ (num 15)
  have h8 : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  have h4 : Γ ⊢[PRAAx] le one (num 4) := Common.one_le_succ (num 3)
  have dif := GaussianNamedDifference.difference_distance _ _ _ _ _ _ _ h16 hp hn
  have fact := (qsub_congr (qmul_commutative (Γ := Γ) P L) (qmul_commutative N L)).eqTrans (multiplication_difference L P N)
  have e : Γ ⊢[PRAAx] distanceBounded (qsub H J) qone two (num 16) := by
    have v := bound_congr (GaussianRationalInverseQuadraticAlgebra.subtract_sum H J qone).eqSymm (.eqRefl _) (.eqRefl _) hunit
    exact distance_radius_mono _ _ _ _ _ _ h8 h16 (le_of_eq_add (d := zero) (by ipra_ring)) v
  have link := distance_triangle_same _ _ _ _ _ _ h16 (distance_congr fact (.eqRefl _) (.eqRefl _) (.eqRefl _) dif) e
  have near := distance_radius_mono _ _ _ _ (num 3) (num 4) h16 h4 (le_of_eq_add (d := num 32) (by ipra_ring)) link
  exact left_factor L (qsub P N) one (num 4) C h4 hC (GaussianRationalWeightedApartness.lower_of_near_unit _ near) hinv

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianDirichletInverseLower
