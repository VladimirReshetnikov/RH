import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleSparse

/-! Use the explicit list of roots and only require probes
on the positive powers whose spacing contains p. This supplies
the signed observations in the original finite test. -/

set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open TerminalCrossScalar (rows subst_rows)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open TerminalLatticeSource (linearGap subst_linearGap targetTable subst_targetTable
  price_paid shared_error rowMargin rowMargin_pos finiteCost subst_finiteCost certified_window
  positiveReadings window integers subst_integers observed subst_observed)
open TerminalLatticeMixed (spacing subst_spacing coefficient orbit subst_orbit action subst_action coordinates
  numerical subst_numerical sampleAt subst_sampleAt sample_of_table requestAt subst_requestAt
  multiplier target_divides dividesRow subst_dividesRow)
open TerminalLatticeCyclic (moments)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sparseRows (p c F G m J B : PTm n) :=
  Fm.all (le (var 0) (Syn.shift J) ⟶ le one (var 0) ⟶
    sparseReading (Syn.shift p) (Syn.shift c) (Syn.shift F) (Syn.shift G)
      (Syn.shift m) (var 0) (Syn.shift B))

ipra_subst sparseRows [Syn.subst_shift,Syn.shift_subst]

theorem sparse_window (p c F G m L u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) (int : Γ ⊢[PRAAx] integers F m)
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) (shape : Γ ⊢[PRAAx] rowShape G m zero)
    (hu : Γ ⊢[PRAAx] le (finiteCost p c F G m L) u)
    (s : Γ ⊢[PRAAx] sparseRows p c F G m L (observed F m u)) :
    Γ ⊢[PRAAx] positiveReadings p c F G m L u := by
  have w := certified_window _ _ _ _ _ _ _ _ _ hm int rank shape (rowMargin_pos _ _ _) hu
  unfold positiveReadings
  ipra_enter [hj,hpos] with [hp,w,s] using [subst_rows,Fermat.subst_prime,subst_sparseRows]
  ipra_scope j sh Δ
  have k := Order.succ_le_succ hj
  ipra_specialize w at j as e with [k] using [window,subst_rows]
  ipra_specialize s at j as a with [hj,hpos] using [sparseRows]
  exact sparse_row _ _ _ _ _ _ _ _ hp k e a

#print axioms sparse_window

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
