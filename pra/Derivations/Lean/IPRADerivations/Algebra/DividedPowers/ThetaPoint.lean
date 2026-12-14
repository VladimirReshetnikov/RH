import IPRADerivations.Algebra.DividedPowers.CurveThetaMotion
import IPRADerivations.Algebra.DividedPowers.CurveMotion
import IPRADerivations.Algebra.DividedPowers.CurveRescale
import IPRADerivations.Algebra.DividedPowers.CurvePoint

/-! # A point and its two theta coordinates at one speed

Package the two equations of motion, both theta equations and their
initial values for use with several rescalings of one history. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients] (c : TableContext Γ)

structure ThetaPoint (a b : PTm n) (r : Carrier c) where
  x : PTm n
  y : PTm n
  v : PTm n
  f : PTm n
  ix : Γ ⊢[PRAAx] entry x zero ≐ coeffZero c.q c.F
  iy : Γ ⊢[PRAAx] entry y zero ≐ coeffZero c.q c.F
  iv : Γ ⊢[PRAAx] entry v zero ≐ coeffZero c.q c.F
  init : Γ ⊢[PRAAx] entry f zero ≐ coeffUnit c.q c.F c.R c.S
  point : onCurve c a x y
  move : motion c a x y r
  theta : thetaMotion c b x v f r

/-- Keep the four stored rows unchanged when rewriting the speed. -/
def thetaPointAt (a b z : PTm n) (r : Carrier c)
    (hr : ofTable c (jetConst c.q c.F c.N z) = r) :
    ThetaPoint c (jetConst c.q c.F (succ c.N) a) (jetConst c.q c.F (succ c.N) b) r := by
  let H := curveHistory c.q c.F c.R c.S a b c.N
  let M := succ c.N
  let f i := jetRescale c.q c.F c.R c.S M z (sequence i M H)
  have init := curve_point_initial c a b
  have et := curve_theta_rescaled_initial c z a b
  refine ⟨f readX, f readY, f readV, f readT, ?_, ?_, et.1, et.2,
    on_curve_rescale c z (curve_point c a b), ?_, ?_⟩
  · exact jet_rescale_initial_zero _ _ _ _ _ _ _ init.1
  · exact jet_rescale_initial_zero _ _ _ _ _ _ _ init.2
  · rw [← hr]
    exact motion_rescale c z (curve_motion c a b)
  · rw [← hr]
    exact curve_theta_rescaled c z a b

#print axioms thetaPointAt



end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
