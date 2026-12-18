import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticePowerDistance

/-!
# Perturbing the endpoints of a lattice distance

Measure proximity by the gauge of a matrix difference. Moving
both endpoints by amounts of strictly higher gauge preserves the
value, also for distinct integral matrices with singular difference.
Integral left multiplication can only increase proximity.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 15500

namespace LeanProofs.IPRA.Analysis.RationalLatticeDivisibility

open_ipra
open Polynomials.Valuations
open RationalLocalTiltingDescent (integralRect_matSub matSub_common_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_self matSub_congr_matEq matMul_sub_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p W m d X Y Z A B M : PTm n}

def distance (p W m d X Y : PTm n) := gauge p W m d (matSub X Y m m)
ipra_subst distance [subst_gauge,subst_matSub]

theorem distance_triangle (a : Γ ⊢[PRAAx] valid p W m d)
    (x : Γ ⊢[PRAAx] integralRect p X m m) (y : Γ ⊢[PRAAx] integralRect p Y m m)
    (z : Γ ⊢[PRAAx] integralRect p Z m m) :
    Γ ⊢[PRAAx] valLE (valMin (distance p W m d X Z) (distance p W m d Y Z))
      (distance p W m d X Y) :=
  ultrametric a (gauge_measured a (integralRect_matSub a.andE₁ x z))
    (gauge_measured a (integralRect_matSub a.andE₁ y z))
    (gauge_measured a (integralRect_matSub a.andE₁ x y))
    (.orI₂ (matEq_symm (matSub_common_right _ _ _ _ _)))

theorem distance_self (a : Γ ⊢[PRAAx] valid p W m d)
    (x : Γ ⊢[PRAAx] integralRect p X m m) : Γ ⊢[PRAAx] valIsInf (distance p W m d X X) :=
  zero_inf a (gauge_measured a (integralRect_matSub a.andE₁ x x)) (matSub_self _ _ _)

private theorem reverse_le (a : Γ ⊢[PRAAx] valid p W m d)
    (x : Γ ⊢[PRAAx] integralRect p X m m) (y : Γ ⊢[PRAAx] integralRect p Y m m) :
    Γ ⊢[PRAAx] valLE (distance p W m d X Y) (distance p W m d Y X) :=
  valLE_trans (valLE_min (valLE_inf_right _ (distance_self a y)) (valLE_refl _))
    (distance_triangle a y x y)

theorem distance_symm (a : Γ ⊢[PRAAx] valid p W m d)
    (x : Γ ⊢[PRAAx] integralRect p X m m) (y : Γ ⊢[PRAAx] integralRect p Y m m) :
    Γ ⊢[PRAAx] valEq (distance p W m d X Y) (distance p W m d Y X) :=
  .andI (reverse_le a x y) (reverse_le a y x)

theorem distance_move (a : Γ ⊢[PRAAx] valid p W m d)
    (x : Γ ⊢[PRAAx] integralRect p X m m) (y : Γ ⊢[PRAAx] integralRect p Y m m)
    (z : Γ ⊢[PRAAx] integralRect p Z m m)
    (lt : Γ ⊢[PRAAx] valLT (distance p W m d X Y) (distance p W m d Z Y)) :
    Γ ⊢[PRAAx] valEq (distance p W m d X Z) (distance p W m d X Y) := by
  have b := distance_triangle a x y z
  have c := valMin_eq_of_lt b (valLT_of_lt_of_le lt (reverse_le a z y))
  exact .andI (valLE_trans (valEq_of_eq c).andE₂ b) (valLE_trans
    (valLE_min (valLE_refl _) (valLE_of_valLT lt)) (distance_triangle a x z y))

theorem distance_perturb (a : Γ ⊢[PRAAx] valid p W m d)
    (x : Γ ⊢[PRAAx] integralRect p X m m) (y : Γ ⊢[PRAAx] integralRect p Y m m)
    (u : Γ ⊢[PRAAx] integralRect p A m m) (v : Γ ⊢[PRAAx] integralRect p B m m)
    (lt : Γ ⊢[PRAAx] valLT (distance p W m d X Y) M)
    (ex : Γ ⊢[PRAAx] valLE M (distance p W m d A X))
    (ey : Γ ⊢[PRAAx] valLE M (distance p W m d B Y)) :
    Γ ⊢[PRAAx] valEq (distance p W m d A B) (distance p W m d X Y) := by
  have h := valEq_trans (distance_symm a v x) (distance_move a x y v (valLT_of_lt_of_le lt ey))
  exact valEq_trans (distance_symm a u v) (valEq_trans (distance_move a v x u
    (valLT_of_lt_of_le (valLT_of_le_of_lt h.andE₁ lt) ex)) h)

theorem distance_left (a : Γ ⊢[PRAAx] valid p W m d)
    (u : Γ ⊢[PRAAx] integralRect p A m m) (x : Γ ⊢[PRAAx] integralRect p X m m)
    (y : Γ ⊢[PRAAx] integralRect p Y m m) (v : Γ ⊢[PRAAx] integralRect p B m m)
    (z : Γ ⊢[PRAAx] integralRect p Z m m)
    (e : Γ ⊢[PRAAx] matEq (matMul A X m m m) B m m)
    (f : Γ ⊢[PRAAx] matEq (matMul A Y m m m) Z m m) :
    Γ ⊢[PRAAx] valLE (distance p W m d X Y) (distance p W m d B Z) :=
  gauge_le_of_left_factor a u (integralRect_matSub a.andE₁ x y) (integralRect_matSub a.andE₁ v z)
    (matEq_symm (matEq_trans (matMul_sub_right _ _ _ _ _ _) (matSub_congr_matEq e f)))

#print axioms distance_triangle
#print axioms distance_self
#print axioms distance_symm
#print axioms distance_move
#print axioms distance_perturb
#print axioms distance_left

end LeanProofs.IPRA.Analysis.RationalLatticeDivisibility
