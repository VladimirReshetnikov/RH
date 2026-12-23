import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.GaussianReconstruction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReductionProduct
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.PowerReductionIntegral

/-! # Evaluating reduced cyclotomic powers at a separated root

Read the integral coordinates of the exact companion orbit at the chosen
precision. Reconstructing a whole Ramanujan column lets us apply the
power test even when the residue characteristic divides φ(D). -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.Coefficients
open LeanProofs.IPRA.Analysis.GaussianResidueDot (matrixResidueColumn)
open TerminalVacuumCyclotomicHornerTrace (arithmetic_signed)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q D j p h F R S W : PTm n}

theorem reduction_reproduces (hq : Γ ⊢[PRAAx] le one q)
    (hD : Γ ⊢[PRAAx] le one D) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] Ramanujan.reproduces matrixResidueColumn q D j (phi D)
      (pairT q (pairT (reduction D) j)) := by
  unfold Ramanujan.reproduces
  ipra_enter [hi] with [hq,hD,hj] using [subst_pairT,subst_reduction,phi]
  refine Ramanujan.reproduces_row (full (Syn.shift D)) _ hq hi hj ?_ ?_ ?_
  · ipra_enter [hb] with [hq,hD,hi] using [subst_pairT,subst_full,phi]
    exact Ramanujan.residue_column_holds hq hD hi
      ((full_at hD hi (in_period hD hb)).eqTrans
        ((period_trace _ hD (le_of_lt hi)).eqSymm.eqTrans (arithmetic_signed _ _)))
  · ipra_enter [hb] with [hD,hj] using [subst_reduction,phi]
    exact matrix_integer hD hb hj
  · exact Ramanujan.residue_column_holds hq hD hi
      ((reconstruct hD hi hj).eqTrans
        ((period_trace _ hD (le_of_lt hi)).eqSymm.eqTrans (arithmetic_signed _ _)))

variable [Coefficients] [ModularCoefficients]

theorem reduced_power (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hh : Γ ⊢[PRAAx] le one h) (nd : Γ ⊢[PRAAx] neg (dvd p D))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (hD : Γ ⊢[PRAAx] le one D) (hj : Γ ⊢[PRAAx] lt j D)
    (sep : Γ ⊢[PRAAx] separatedPowers (pw p h) F R S W D) :
    Γ ⊢[PRAAx] scalarPowerSum matrixResidueColumn (pw p h) F R S W (phi D)
      (pairT (pw p h) (pairT (reduction D) j)) ≐ coeffPower (pw p h) F R S W j :=
  Ramanujan.power_relation hp hh nd hF hR hD hj (Totient.phi_le_self D) sep
    (reduction_reproduces (le_trans Common.one_le_two (le_trans hp.andE₁ (le_base_pw hh))) hD hj)

#print axioms reduction_reproduces
#print axioms reduced_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
