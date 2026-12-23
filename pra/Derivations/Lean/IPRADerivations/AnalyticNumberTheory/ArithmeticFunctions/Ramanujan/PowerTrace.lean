import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.PowerReduction
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ShiftedTrace

/-! # Shifted traces of companion powers -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalRightPadding (pad subst_pad pad_length)
open TerminalVacuumCyclotomicEvaluation (coeffBody)
open TerminalVacuumCyclotomicHornerTrace (exactTrace)
open TerminalVacuumZetaCoordinate (numerator)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q i : PTm n}

def shifted (P j b : PTm n) := pad (powers P j) b
def degree (P b : PTm n) := pred (phi P) + b
def actual (P j b : PTm n) := exactTrace (shifted P j b) (degree P b) P

ipra_subst shifted [subst_pad,subst_powers]
ipra_subst degree [phi]
ipra_subst actual [exactTrace,GaussianRationalFiniteSum.subst_sum,subst_degree,subst_shifted]

def address (q j : PTm n) := pairT (powers q j) (pred (phi q))
ipra_subst address [subst_powers,phi]

theorem shifted_size (P j b : PTm n) (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] length (shifted P j b) ≐ succ (degree P b) :=
  (pad_length _ _).eqTrans
    ((congrAdd ((size _ _).eqTrans (Common.pos_of_one_le (AnalyticNumberTheory.Order.phi_positive hp))) (.eqRefl b)).eqTrans
      (succ_add _ _))

/-- Read one column with its conjugate shift, at any exponent j. -/
theorem numerator_shift (j : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] le i q) :
    Γ ⊢[PRAAx] numerator coeffBody q i (phi q) (address q j) ≐ actual q j (monus q i) := by
  have e := Common.pos_of_one_le (AnalyticNumberTheory.Order.phi_positive hq)
  have read := TerminalVacuumCyclotomicShiftedTrace.trace_shift (powers q j) (pred (phi q)) q i
    ((size q j).eqTrans e) hi
  exact (sum_index_congr _ e (.eqRefl _)).eqTrans read.eqSymm

#print axioms shifted_size
#print axioms numerator_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
