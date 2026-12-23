import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReductionTrace

/-! The shifted trace of a reduced monomial is exactly a residue-difference
entry of the full periodic table. This applies at every positive conductor. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open GaussianPolynomialDeterminantTerms (subst_cell)
open SpreadNeighborCyclotomic (traceProduct unit_parts read_scan translated_product exchanged_product)
open TerminalVacuumCyclotomicHornerTrace (arithmetic arithmetic_signed subst_arithmetic)
open TerminalVacuumCyclotomicEvaluation (coeffBody)
open TerminalVacuumZetaCoordinate (numerator)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q i : PTm n}

theorem exact_at (j b : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] actual q j b ≐ arithmetic q (j+b) := by
  ipra_rw [Common.pos_of_one_le hq] using [subst_actual,subst_arithmetic]
  exact exact_shift _ _ _

theorem period_trace (j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] le i q) :
    Γ ⊢[PRAAx] arithmetic q (j+monus q i) ≐ traceProduct q i j := by
  have shift : Γ ⊢[PRAAx] rem (j+monus q i+i) q ≐ rem j q := by
    refine (congrAp2 remF ?_ (.eqRefl q)).eqTrans (rem_add_mul' (q := one) (Common.pos_of_one_le hq))
    exact (by ipra_ring : Γ ⊢[PRAAx] j+monus q i+i ≐ j+(i+monus q i)).eqTrans
      ((congrAdd (.eqRefl _) (eq_add_of_le hi).eqSymm).eqTrans (by ipra_ring))
  refine (arithmetic_signed _ _).eqTrans ((unit_parts _ hq).eqSymm.eqTrans
    ((translated_product _ _ i).eqSymm.eqTrans ((read_scan _ _ hq).eqSymm.eqTrans ?_)))
  ipra_rw [shift] using [subst_cell]
  exact (read_scan _ _ hq).eqTrans (exchanged_product _ _ _)

theorem arithmetic_at (j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] le i q) :
    Γ ⊢[PRAAx] TerminalVacuumZetaCoordinate.arithmetic q i j ≐ traceProduct q i j :=
  (TerminalVacuumZetaCoordinate.arithmetic_shift q i j hi).eqTrans (period_trace j hq hi)

theorem numerator_at (j : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] le i q) :
    Γ ⊢[PRAAx] numerator coeffBody q i (phi q) (address q j) ≐ traceProduct q i j :=
  (numerator_shift j hq hi).eqTrans ((exact_at j (monus q i) hq).eqTrans (period_trace j hq hi))

#print axioms numerator_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
