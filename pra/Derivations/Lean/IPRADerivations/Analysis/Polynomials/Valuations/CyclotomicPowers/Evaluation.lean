import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeTransfer
import IPRADerivations.Analysis.Polynomials.Horner.MatrixTables.PointTransfer
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicPowers.Aggregate

/-!
# Evaluation at Zʲ−I with the original gauge

The rewritten grids have different generators and different levels.
After Horner evaluation each row agrees with the actual matrix at
Zʲ−I, measured using the initial generator U.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicPowers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val cof_not_dvd)
open CyclotomicAverage (raw root subst_root valid value_int)
open RationalCyclicAction (power subst_power power_integral)
open RationalCyclotomicLattice (action localValue subst_localValue valid_of_action unit_gauge)
open RationalLatticeDivisibility (gauge_congr)
open RationalLocalTiltingDescent (integralRect_matSub)
open RationalMatrixAlgebra
open RationalMatrixHorner (input integral point subst_point point_congr point_integral)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H h N x j M : PTm n}

def argument (Z m j : PTm n) := matSub (power Z m j) (identityMat m) m m
ipra_subst argument [subst_matSub,subst_power,subst_identityMat]

def evaluate (p U m H N x Z j : PTm n) :=
  localValue p U m H (point m N x (argument Z m j) N)
ipra_subst evaluate [subst_localValue,subst_point,subst_argument]

theorem argument_integral (i j h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (s : Γ ⊢[PRAAx] action p U m H) :
    Γ ⊢[PRAAx] integralRect p (argument (root p U m H h i) m j) m m :=
  integralRect_matSub hp (power_integral _ _ _ _ hp (power_integral _ _ _ _ hp
    (power_integral _ _ _ _ hp s.andE₁))) (integralRect_identityMat _ _ hp)

theorem evaluate_eq (i : PTm n) (hp : Γ ⊢[PRAAx] prime p) (s : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (a : Γ ⊢[PRAAx] integral input p m N x)
    (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M)
    (lo : Γ ⊢[PRAAx] le M h) (hi : Γ ⊢[PRAAx] le h H) :
    Γ ⊢[PRAAx] valEq (evaluate p U m H N x (root p U m H h i) j)
      (raw p (turn p U m j) m H (down p h j) N x i) := by
  have v : Γ ⊢[PRAAx] valid p (turn p U m j) m H (down p h j) N x :=
    .andI hp (.andI (turn_action hp s hj) (.andI (le_trans (down_le p h j) hi) (.andI hN a)))
  have eq := root_power U m i hp.andE₁ (le_trans (le_of_lt (order_lt hp.andE₁ hj b)) lo) hi
  have y := value_int i v
  exact valEq_trans (gauge_congr (valid_of_action hp s)
    (point_integral N hp hN (argument_integral i j h hp s) a) y
    (point_congr x N hN (matSub_congr_matEq (matEq_symm eq) (matEq_refl _ _ _))))
    (valEq_symm (unit_gauge hp s (cof_not_dvd hp.andE₁ (Common.pos_of_one_le hj)) y))

#print axioms argument_integral
#print axioms evaluate_eq

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicPowers
