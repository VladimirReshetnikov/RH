import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicActionDot
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.PowerReduction
import IPRADerivations.Core.OffsetOrder

/-! # Reading a cyclotomic action from the table of reduced powers

A coefficient in row b shifts the exponent by φ(D) − 1 − b. The table
already contains every required column when twice the degree is at most D. -/

set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramTable (cyclotomicRow)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction (modulus reduction at_slot)
open GaussianMonicShiftedOrbit (orbit_table_cell)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMultiplicationMatrix (slot slot_range)
open RationalGaussianEmbedding (embed scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem action_orbit_at_of_lt (D i j b : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (phi D)) (hb : Γ ⊢[PRAAx] lt b (phi D))
    (hit : Γ ⊢[PRAAx] lt (j + slot (phi D) b) D) :
    Γ ⊢[PRAAx] cell (actionOrbit (cyclotomicRow D) (phi D) j) (slot (phi D) i) b ≐
      cell (reduction D) i (j + slot (phi D) b) :=
  (orbit_table_cell (modulus D) (phi D) zero (embed scalarZero) (phi D) j
    (slot (phi D) i) b (slot_range _ _ hi) hb).eqTrans (at_slot hi hit).eqSymm

theorem action_orbit_lt (D j b : PTm n) (bound : Γ ⊢[PRAAx] le (phi D + phi D) D)
    (hj : Γ ⊢[PRAAx] lt j (phi D)) (hb : Γ ⊢[PRAAx] lt b (phi D)) :
    Γ ⊢[PRAAx] lt (j + slot (phi D) b) D :=
  lt_of_lt_of_le (Order.add_lt_add_left j (slot_range _ _ hb))
    (le_trans (add_le_add_right _ (le_of_lt hj)) bound)

theorem action_orbit_at (D i j b : PTm n) (bound : Γ ⊢[PRAAx] le (phi D + phi D) D)
    (hi : Γ ⊢[PRAAx] lt i (phi D)) (hj : Γ ⊢[PRAAx] lt j (phi D)) (hb : Γ ⊢[PRAAx] lt b (phi D)) :
    Γ ⊢[PRAAx] cell (actionOrbit (cyclotomicRow D) (phi D) j) (slot (phi D) i) b ≐
      cell (reduction D) i (j + slot (phi D) b) :=
  action_orbit_at_of_lt D i j b hi hb (action_orbit_lt D j b bound hj hb)

#print axioms action_orbit_at_of_lt
#print axioms action_orbit_lt
#print axioms action_orbit_at

end LeanProofs.IPRA.Analysis.RationalMonicAction
