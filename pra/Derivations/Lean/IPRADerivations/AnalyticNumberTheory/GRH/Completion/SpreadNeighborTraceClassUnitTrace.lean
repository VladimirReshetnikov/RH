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

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN)
open LeanProofs.IPRA.AnalyticNumberTheory.ConvolutionSigned (convolution weight productLaw)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val isP)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open TerminalVacuumRamanujanCycle (amount subst_amount)
open SourceCoefficientReductionSignedScalar (signed signed_congr signed_congr_parts signed_mul subst_signed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p q k y d e : PTm n}

open SpreadNeighborCoefficientCount (natural_signed)
open SourceCoefficientReductionSignedScalar (signed_neg signed_add)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qsub_congr qadd_congr)
open TerminalVacuumRamanujanTrace (observed_at)
open TerminalVacuumRamanujanSchedule (phase)
open TerminalVacuumCyclotomicCompactTrace (powerTrace power_trace_eq)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

theorem signed_difference (a b : PTm n) :
    Γ ⊢[PRAAx] qsub (naturalPoint a) (naturalPoint b) ≐ signed a b := by
  refine (qsub_congr (natural_signed _) (natural_signed _)).eqTrans ?_
  unfold qsub
  exact (qadd_congr (.eqRefl _) (signed_neg _ _)).eqTrans ((signed_add _ _ _ _).eqTrans
     (signed_congr (by ipra_ring)))

theorem sampled_power (p k t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (late : Γ ⊢[PRAAx] le (phase q t) p) :
    Γ ⊢[PRAAx] distanceBounded (powerTrace p q k) (traceProduct q k zero) one (unit t) :=
  distance_congr (power_trace_eq p q k hq).eqSymm
   ((signed_difference _ _).eqTrans (unit_parts k hq).eqSymm) (.eqRefl _) (.eqRefl _) (observed_at p q k t hq late)

def offset (q i j : PTm n) := i+pred q*j
ipra_subst offset

theorem offset_wrap (i j : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (offset q i j+j) q ≐ rem i q := by
  have v := Common.pos_of_one_le hq
  refine (congrAp2 remF ?_ (.eqRefl q)).eqTrans (rem_add_mul' (q:=j) v)
  unfold offset
  ipra_rw [v,pred_succ]; ipra_ring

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
