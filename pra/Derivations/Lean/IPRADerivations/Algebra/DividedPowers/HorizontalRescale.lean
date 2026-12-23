import IPRADerivations.Algebra.DividedPowers.HorizontalMotion
import IPRADerivations.Algebra.DividedPowers.TableCalculusMap
import IPRADerivations.Algebra.DividedPowers.CurveSecondOrder
import IPRADerivations.Algebra.DividedPowers.SecondOrderRescale

/-! # Computing the weighted horizontal coordinate before extending scalars

If z² is the image of B, the series z² X(zZ) can be computed over
the source as the solution with forcing 2B² and linear term Ba².
The argument uses uniqueness of the second-order equation and
works even when z is a zero divisor. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def horizontalSquare (q F R S d a B : PTm n) :=
  let mul := coeffMul q F R S
  let A := coeffScale q F two (mul B B)
  let C := mul B (mul a a)
  sequence readX (succ d) (horizontalHistory q F R S A C d)

omit [Coefficients] in
ipra_subst horizontalSquare [subst_sequence,subst_horizontalHistory,subst_coeffScale,subst_coeffMul]

variable [ModularCoefficients] (c b : TableContext Γ) (f : PTm 2) (t : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S t)
    (len : Γ ⊢[PRAAx] le b.N c.N)

theorem horizontal_motion_map {A C : Carrier c} {X U : PTm n}
    (s : HorizontalMotion c A C X U) :
    let φ := coefficientMap c b f t hom len
    let j := jetMap f (succ c.N) t
    HorizontalMotion b (φ A) (φ C) (j X) (j U) := by
  have pos := Common.one_le_succ (Γ := Γ) c.N
  have val (Y : PTm n) := coefficientMap_table_long c b f t hom len (succ c.N) Y
    (le_trans len (le_succ_self _))
  refine ⟨jet_map_initial_zero f _ _ _ _ _ _ _ _ _ _ _ hom pos s.ix,
    jet_map_initial_zero f _ _ _ _ _ _ _ _ _ _ _ hom pos s.iu, ?_, ?_⟩
  · simpa only [coefficientMap_slope,val] using congrArg (coefficientMap c b f t hom len) s.sx
  · simpa only [coefficientMap_slope,map_add,map_mul,map_pow,map_ofNat,val] using
      congrArg (coefficientMap c b f t hom len) s.su

include hom len in
theorem horizontal_square_map (a B z : PTm n)
    (sq : constantTable b (inst2 f B t) = constantTable b z ^ 2) :
    let H := curveHistory b.q b.F b.R b.S (inst2 f a t) (coeffZero b.q b.F) b.N
    let X := sequence readX (succ b.N) H
    let W := horizontalSquare c.q c.F c.R c.S c.N a B
    ofTable b (jetMap f (succ c.N) t W) = constantTable b z ^ 2 *
      ofTable b (jetRescale b.q b.F b.R b.S (succ b.N) z X) := by
  intro H X W
  let M := coeffMul c.q c.F c.R c.S
  let A := coeffScale c.q c.F two (M B B)
  let C := M B (M a a)
  have src := horizontal_motion_map c b f t hom len (horizontal_motion c A C)
  dsimp only at src
  unfold A C M at src
  simp only [constant_table_two, constant_table_mul, map_mul, map_ofNat, coefficientMap_constant, sq] at src
  let a' := inst2 f a t
  have dst := second_order_rescale b z (curve_second_order b a' (coeffZero b.q b.F))
  dsimp only at dst
  have fixed : rescaleHom b z (constantTable b a') = constantTable b a' :=
    rescale_const b z b.N a' (le_refl _)
  rw [map_pow, fixed, map_ofNat] at dst
  refine Eq.trans ?_ ((weighted_rescale_value b z 2 X).trans
    (congrArg (constantTable b z ^ 2 * ·) (rescale_table_succ b z X)))
  refine horizontal_unique b src ⟨dst.ix,dst.iu,dst.sx,?_⟩
  rw [dst.su]
  unfold a'
  ring

#print axioms subst_horizontalSquare
#print axioms horizontal_motion_map
#print axioms horizontal_square_map

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
