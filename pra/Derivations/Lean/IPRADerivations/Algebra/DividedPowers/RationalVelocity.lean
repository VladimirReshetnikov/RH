import IPRADerivations.Algebra.DividedPowers.EulerTableStep
import IPRADerivations.Algebra.DividedPowers.TableScalars
import IPRADerivations.Algebra.DividedPowers.RationalMapIdentity

/-! # The velocity table of a motion on the translated cubic

At any shorter precision the table v = 2y + ax represents the
velocity in the x direction. The cubic relation and the equations
of motion then involve only x and v when a is constant. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def velocity (q F R S M a x y : PTm n) :=
  jetAdd q F M (jetScale q F M two y) (tableMul q F R S M a x)
omit [Coefficients] in
ipra_subst velocity [subst_jetAdd,subst_jetScale,subst_tableMul]

theorem velocity_initial (q F R S M a x y : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hx : Γ ⊢[PRAAx] entry x zero ≐ coeffZero q F)
    (hy : Γ ⊢[PRAAx] entry y zero ≐ coeffZero q F) :
    Γ ⊢[PRAAx] entry (velocity q F R S M a x y) zero ≐ coeffZero q F := by
  refine (jet_add_at _ _ _ _ _ _ hM).eqTrans ((sum_congr _ _ ?_ ?_).eqTrans (empty_add_empty _ _))
  · exact (jet_scale_at _ _ _ _ _ _ hM).eqTrans
      ((scalar_right_congr _ _ _ hy).eqTrans (scalar_zero_vec _ _ _))
  · exact (table_mul_at _ _ _ _ _ _ _ _ hM).eqTrans
      (binomial_zero_right _ _ _ _ _ _ _ _ ((jet_entry _ _).eqTrans hx))

variable [ModularCoefficients] (c : TableContext Γ)

theorem of_table_scale_two_long (M Y : PTm n) (hM : Γ ⊢[PRAAx] le c.N M) :
    ofTable c (jetScale c.q c.F M two Y) = 2 * ofTable c Y :=
  (of_table_sequence_long c _ M _ hM).trans (of_table_scale_two c Y)

theorem slope_scale_two (M Y : PTm n) (hM : Γ ⊢[PRAAx] le (succ c.N) M) :
    slope c (jetScale c.q c.F M two Y) = 2 * slope c Y :=
  (of_table_congr c (table_diff_scale _ _ _ _ _ _ hM)).trans (of_table_scale_two c _)

theorem of_table_velocity (M a x y : PTm n) (hM : Γ ⊢[PRAAx] le c.N M) :
    ofTable c (velocity c.q c.F c.R c.S M a x y) =
      2 * ofTable c y + ofTable c a * ofTable c x := by
  rw [velocity, of_table_add_long c M _ _ hM, of_table_scale_two_long c M _ hM,
    of_table_mul_long c M _ _ hM]

theorem velocity_square (M a x y : PTm n) (hM : Γ ⊢[PRAAx] le c.N M)
    (p : onCurve c a x y) :
    ofTable c (velocity c.q c.F c.R c.S M a x y) ^ 2 =
      RationalMap.H (ofTable c a) (ofTable c x) := by
  rw [of_table_velocity c M a x y hM]
  exact RationalMap.velocity_sq _ _ _ p

theorem slope_x_velocity (M a x y : PTm n) (r : Carrier c)
    (hM : Γ ⊢[PRAAx] le c.N M) (v : motion c a x y r) :
    slope c x = r * ofTable c (velocity c.q c.F c.R c.S M a x y) := by
  rw [of_table_velocity c M a x y hM]
  exact v.1

theorem slope_velocity (M a x y : PTm n) (r : Carrier c)
    (hM : Γ ⊢[PRAAx] le (succ c.N) M) (ha : slope c a = 0) (v : motion c a x y r) :
    slope c (velocity c.q c.F c.R c.S M a x y) =
      r * RationalMap.K (ofTable c a) (ofTable c x) := by
  rw [velocity, slope_add c M _ _ hM, slope_scale_two c M _ hM, slope_mul c M _ _ hM,
    ha, v.1, v.2]
  simpa using RationalMap.velocity_derivative (ofTable c a) (ofTable c x) (ofTable c y) r

#print axioms velocity_initial
#print axioms of_table_scale_two_long
#print axioms slope_scale_two
#print axioms of_table_velocity
#print axioms velocity_square
#print axioms slope_x_velocity
#print axioms slope_velocity

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
