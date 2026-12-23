import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReductionProduct

/-! Both rectangular restrictions of the full periodic table come from the
leading block C. Their common expression gives P = (RᵀC)R. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadNeighborCyclotomic (traceProduct exchanged_product basis_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q i j : PTm n}

def front (q : PTm n) := rightMap (core q) (reduction q) (phi q) (phi q) q
def back (q : PTm n) := rightMap (dual q) (core q) q (phi q) (phi q)

ipra_subst front [subst_rightMap,subst_core,subst_reduction,phi]
ipra_subst back [subst_rightMap,subst_dual,subst_core,phi]

theorem front_at (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i (phi q)) (hj : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] cell (front q) i j ≐ traceProduct q i j := by
  have h := le_of_lt (in_period hq hi)
  refine (row_numerator (M := core q) hq hi hj ?_).eqTrans (numerator_at j hq h)
  unfold arithmeticRow
  ipra_enter [hr] with [hq,hi,h] using [subst_core,phi]
  exact (basis_entry hi hr).eqTrans (arithmetic_at _ hq h).eqSymm

theorem back_at (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i q) (hj : Γ ⊢[PRAAx] lt j (phi q)) :
    Γ ⊢[PRAAx] cell (back q) i j ≐ traceProduct q i j := by
  have h := le_of_lt (in_period hq hj)
  refine (column_numerator (M := core q) hq hi hj ?_).eqTrans
    ((numerator_at i hq h).eqTrans (exchanged_product _ _ _))
  unfold arithmeticColumn
  ipra_enter [hr] with [hq,hj,h] using [subst_core,phi]
  exact (basis_entry hr hj).eqTrans
    ((exchanged_product _ _ _).eqTrans (arithmetic_at _ hq h).eqSymm)

theorem factor (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i q) (hj : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] cell (rightMap (back q) (reduction q) q (phi q) q) i j ≐ cell (full q) i j := by
  refine (row_numerator (M := back q) hq hi hj ?_).eqTrans
    ((numerator_at j hq (le_of_lt hi)).eqTrans (full_at hq hi hj).eqSymm)
  unfold arithmeticRow
  ipra_enter [hr] with [hq,hi] using [subst_back,phi]
  exact (back_at hq hi hr).eqTrans (arithmetic_at _ hq (le_of_lt hi)).eqSymm

#print axioms front_at
#print axioms back_at
#print axioms factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
