import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalDifference
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.RootOffset
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicCompactTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassUnitSieve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassTranslate

/-! Compare the primitive power observations with the calculated
metric. A cyclic rather than a truncated difference gives the same
formula for both triangles of the matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalMetric (distanceBounded)
open TerminalVacuumRamanujanTrace (observed_at)
open TerminalVacuumRamanujanSchedule (phase)
open TerminalVacuumCyclotomicCompactTrace (powerTrace power_trace_eq)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q : PTm n}

theorem sampled_power (p k t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (late : Γ ⊢[PRAAx] le (phase q t) p) :
    Γ ⊢[PRAAx] distanceBounded (powerTrace p q k) (traceProduct q k zero) one (unit t) :=
  distance_congr (power_trace_eq p q k hq).eqSymm
   ((signed_difference _ _).eqTrans (unit_parts k hq).eqSymm) (.eqRefl _) (.eqRefl _) (observed_at p q k t hq late)

theorem read_scan (i j : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] cell (form (factorScan (factorCount q) q)) (rem i q) (rem j q) ≐ traceProduct q i j := by
  have h : Γ ⊢[PRAAx] observe (factorScan (factorCount q) q) i j ≐ traceProduct q i j :=
    scan_entry (baseInput primeList) (scaleInput primeList powerList) (factorCount q) q i j
  unfold observe at h
  ipra_rw [factor_period hq] at h using [subst_cell]
  exact h

theorem offset_trace (i j : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] traceProduct q (offset q i j) zero ≐ traceProduct q i j := by
  refine (translated_product q (offset q i j) j).eqSymm.eqTrans
    ((read_scan _ _ hq).eqSymm.eqTrans ?_)
  ipra_rw [offset_wrap i j hq] using [subst_cell]
  exact read_scan i j hq

theorem sampled_entry {i j : PTm n} (t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i (phi q)) (hj : Γ ⊢[PRAAx] lt j (phi q))
    (late : Γ ⊢[PRAAx] le (phase q t) p) :
    Γ ⊢[PRAAx] distanceBounded (powerTrace p q (offset q i j)) (cell (form (powerBasis q)) i j) one (unit t) :=
  distance_congr (.eqRefl _) ((offset_trace i j hq).eqTrans (basis_entry hi hj).eqSymm)
    (.eqRefl _) (.eqRefl _) (sampled_power p _ t hq late)

#print axioms sampled_power
#print axioms sampled_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
