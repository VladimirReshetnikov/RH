import IPRADerivations.Algebra.DividedPowers.EulerThetaIdentity
import IPRADerivations.Algebra.DividedPowers.RationalVelocity
import IPRADerivations.Algebra.DividedPowers.TableRestriction
import IPRADerivations.Algebra.FiniteSeries.UnitTail

/-! # The Euler denominator and its derivative tables

Both tables retain one extra entry. The initial terms follow from
x(0) = z(0) = 0. Constant speed tables let us compute the acceleration
using the velocity equations at the shorter precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients
open Euler
open SeriesExpr (atom)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

def thetaDen (x z : PTm n) :=
  tableEval c.q c.F c.R c.S (succ c.N) (denExpr x z)

def thetaDenVelocity (a x y z w R S : PTm n) :=
  let V := velocity c.q c.F c.R c.S (succ c.N) a
  tableEval c.q c.F c.R c.S (succ c.N)
    (-(atom R * atom (V x y) * atom z + atom S * atom (V z w) * atom x))

theorem theta_den_initial (x z : PTm n) (hz : Γ ⊢[PRAAx] entry z zero ≐ coeffZero c.q c.F) :
    Γ ⊢[PRAAx] entry (thetaDen c x z) zero ≐ coeffUnit c.q c.F c.R c.S := by
  have pos := table_modulus_pos c
  have len := Common.one_le_succ (Γ := Γ) c.N
  have neg := table_eval_initial c.q c.F c.R c.S (succ c.N) (-(atom x * atom z))
    pos c.hF len (Or.inr hz)
  have sq := unit_square c.q c.F c.R c.S c.hq c.hF c.hR
  refine (jet_add_at _ _ _ _ _ _ len).eqTrans ((add_comm_vec _ _ _ _).eqTrans ?_)
  exact (sum_congr _ _ neg ((jet_unit_at_zero _ _ _ _ _ len).eqTrans sq.eqSymm)).eqTrans
    ((zero_add_product _ _ _ _ _ _ pos).eqTrans sq)

theorem theta_den_velocity_initial (a x y z w R S : PTm n)
    (hx : Γ ⊢[PRAAx] entry x zero ≐ coeffZero c.q c.F)
    (hz : Γ ⊢[PRAAx] entry z zero ≐ coeffZero c.q c.F) :
    Γ ⊢[PRAAx] entry (thetaDenVelocity c a x y z w R S) zero ≐ coeffZero c.q c.F := by
  unfold thetaDenVelocity
  exact table_eval_initial _ _ _ _ _ _ (table_modulus_pos c) c.hF (Common.one_le_succ _)
    ⟨Or.inr hz, Or.inr hx⟩

variable [ModularCoefficients]

theorem of_table_theta_den (x z : PTm n) :
    ofTable c (thetaDen c x z) = den (ofTable c x) (ofTable c z) :=
  (of_table_eval c _ (denExpr x z) (le_succ_self _)).trans (sub_eq_add_neg _ _).symm

theorem of_table_theta_den_full (x z : PTm n) :
    let j := ofTable (atLength c (succ c.N))
    j (thetaDen c x z) = den (j x) (j z) :=
  (of_table_eval (atLength c (succ c.N)) _ (denExpr x z) (le_refl _)).trans (sub_eq_add_neg _ _).symm

theorem of_table_theta_den_velocity (a x y z w R S : PTm n) :
    let t := ofTable c
    t (thetaDenVelocity c a x y z w R S) = denVelocity (t a) (t x) (t y) (t z) (t w) (t R) (t S) := by
  let V := velocity c.q c.F c.R c.S (succ c.N) a
  let t := ofTable c
  dsimp only [thetaDenVelocity]
  rw [of_table_eval c _ _ (le_succ_self _)]
  change -(t R * t (V x y) * t z + t S * t (V z w) * t x) = _
  dsimp only [V,t]
  rw [of_table_velocity c _ _ _ _ (le_succ_self _), of_table_velocity c _ _ _ _ (le_succ_self _)]
  rfl

theorem slope_theta_den (a x y z w R S : PTm n)
    (v : motion c a x y (ofTable c R)) (u : motion c a z w (ofTable c S)) :
    slope c (thetaDen c x z) = ofTable c (thetaDenVelocity c a x y z w R S) := by
  rw [thetaDen, slope_eval c _ _ (le_refl _), of_table_theta_den_velocity]
  change 0 + -(slope c x * ofTable c z + ofTable c x * slope c z) = _
  rw [v.1, u.1, denVelocity]
  ring

theorem slope_theta_den_velocity (a x y z w R S : PTm n)
    (ha : slope c a = 0) (hR : slope c R = 0) (hS : slope c S = 0)
    (v : motion c a x y (ofTable c R)) (u : motion c a z w (ofTable c S)) :
    let t := ofTable c
    slope c (thetaDenVelocity c a x y z w R S) =
      denAcceleration (t a) (t x) (t y) (t z) (t w) (t R) (t S) := by
  let V := velocity c.q c.F c.R c.S (succ c.N) a
  let t := ofTable c
  let d := slope c
  dsimp only [thetaDenVelocity]
  rw [slope_eval c _ _ (le_refl _)]
  change -(((d R * t (V x y) + t R * d (V x y)) * t z + t R * t (V x y) * d z) +
    ((d S * t (V z w) + t S * d (V z w)) * t x + t S * t (V z w) * d x)) = _
  dsimp only [V,t,d]
  rw [hR, hS, v.1, u.1, slope_velocity c _ _ _ _ _ (le_refl _) ha v,
    slope_velocity c _ _ _ _ _ (le_refl _) ha u, of_table_velocity c _ _ _ _ (le_succ_self _),
    of_table_velocity c _ _ _ _ (le_succ_self _), denAcceleration]
  ring

#print axioms theta_den_initial
#print axioms theta_den_velocity_initial
#print axioms of_table_theta_den
#print axioms of_table_theta_den_full
#print axioms of_table_theta_den_velocity
#print axioms slope_theta_den
#print axioms slope_theta_den_velocity

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
