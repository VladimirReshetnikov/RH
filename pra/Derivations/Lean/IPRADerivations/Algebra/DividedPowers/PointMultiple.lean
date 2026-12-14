import IPRADerivations.Algebra.DividedPowers.PointAddition
import IPRADerivations.Algebra.DividedPowers.PointIteration

/-! # Initial and successor rules for the polynomial giving a multiple

At step i the two outer polynomials represent the speed (i+1)r.
The invariant is phrased as two exact equalities of tables. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def multipleAt (q F R S d a X Y r x y i : PTm n) :=
  let P := pointIteration q F R S (succ d) a x y i
  representsPoint q F R S d X Y (coeffScale q F (succ i) r) (fstT P) (sndT P)
omit [Coefficients] in
ipra_subst multipleAt [subst_pointIteration,subst_representsPoint,subst_coeffScale]

theorem multiple_initial (q F R S d a X Y r x y : PTm n)
    (fixed : Γ ⊢[PRAAx] coeffScale q F one r ≐ r)
    (p : Γ ⊢[PRAAx] representsPoint q F R S d X Y r x y) :
    Γ ⊢[PRAAx] multipleAt q F R S d a X Y r x y zero := by
  unfold multipleAt
  dsimp only
  ipra_rw [point_iteration_zero,fst_pair,snd_pair,fixed] using [subst_representsPoint]
  exact p

variable [ModularCoefficients] (c : TableContext Γ)

theorem multiple_step (a X Y r x y i : PTm n)
    (low : Γ ⊢[PRAAx] jetVanish c.q c.F (succ c.N) Y one)
    (hx : Γ ⊢[PRAAx] entry x zero ≐ coeffZero c.q c.F)
    (fixed : Γ ⊢[PRAAx] coeffScale c.q c.F one r ≐ r)
    (p : Γ ⊢[PRAAx] representsPoint c.q c.F c.R c.S c.N X Y r x y)
    (h : sumAt c a X Y r (coeffScale c.q c.F (succ i) r))
    (ih : Γ ⊢[PRAAx] multipleAt c.q c.F c.R c.S c.N a X Y r x y i) :
    Γ ⊢[PRAAx] multipleAt c.q c.F c.R c.S c.N a X Y r x y (succ i) := by
  have step : Γ ⊢[PRAAx] coeffScale c.q c.F (succ (succ i)) r ≐
      coeffAdd c.q c.F r (coeffScale c.q c.F (succ i) r) := by
    ipra_rw [succ_eq_add_one,scalar_add_vec _ _ _ _ _ (table_modulus_pos c),fixed] using
      [subst_coeffScale,subst_coeffAdd]
    exact add_comm_vec _ _ _ _
  let P := pointIteration c.q c.F c.R c.S (succ c.N) a x y i
  have add := represents_add c a X Y r _ x y (fstT P) (sndT P) low hx p ih h
  unfold multipleAt
  dsimp only
  ipra_rw [step,point_iteration_succ] using [subst_representsPoint]
  unfold addPair
  ipra_rw [fst_pair,snd_pair] using [subst_representsPoint]
  exact add

#print axioms multiple_initial
#print axioms multiple_step

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
