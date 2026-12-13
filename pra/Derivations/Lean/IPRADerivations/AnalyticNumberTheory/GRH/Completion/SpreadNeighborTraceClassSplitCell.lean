import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassUnitTrace

/-! Identify the signed integral power-basis cell itself with the finite split trace plus an explicit integral multiple of p². Both corrections are computed and require no inverse of the trace or the degree. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open LeanProofs.IPRA.Analysis
open SpreadNeighborCyclotomic (offset traceProduct offset_trace basis_entry unit_parts powerBasis form)
open TerminalVacuumRamanujanTrace (part subst_part)
open SourceCoefficientReductionSignedScalar (signed signed_congr)
open LeanProofs.IPRA.Foundations.ChineseRemainder (eq_add_quo_of_rem_eq)
open GaussianPolynomialDeterminantTerms (cell)
open Totient (phi)

def correctionPlus (p q k : PTm n) := quo (part true q k) (p*p)
def correctionMinus (p q k : PTm n) :=
  quo (part false q k + trace q (wave p q k)) (p*p)

ipra_subst correctionPlus [subst_part]
ipra_subst correctionMinus [subst_part,subst_trace,subst_wave]

theorem trace_exact (k : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (ap : Γ ⊢[PRAAx] rem p q ≐ one) :
    Γ ⊢[PRAAx] traceProduct q k zero ≐
      signed (trace q (wave p q k) + p*p*correctionPlus p q k) (p*p*correctionMinus p q k) := by
  have u := le_trans Common.one_le_two hp.andE₁
  have e := eq_add_quo_of_rem_eq (Common.pos_of_one_le (Common.one_le_mul p p u u))
    (trace_mod k hp hq ap)
  refine (unit_parts k hq).eqTrans (signed_congr ?_)
  unfold correctionPlus correctionMinus
  exact e.eqTrans (by ipra_ring)

theorem split_cell (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (ap : Γ ⊢[PRAAx] rem p q ≐ one) (hi : Γ ⊢[PRAAx] lt i (phi q)) (hj : Γ ⊢[PRAAx] lt j (phi q)) :
    let k := offset q i j
    Γ ⊢[PRAAx] cell (form (powerBasis q)) i j ≐
      signed (trace q (wave p q k) + p*p*correctionPlus p q k) (p*p*correctionMinus p q k) :=
  (basis_entry hi hj).eqTrans ((offset_trace i j hq).eqSymm.eqTrans (trace_exact _ hp hq ap))

#print axioms split_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
