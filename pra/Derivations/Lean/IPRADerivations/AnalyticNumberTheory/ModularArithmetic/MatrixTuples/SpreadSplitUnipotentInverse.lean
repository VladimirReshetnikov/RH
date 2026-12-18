import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitUnipotentPhase
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleReversal

/-! # Inversion in the pure subgroup -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 19500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open SpreadDualVolume (dimension)
open SpreadSingular (pair_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r k f g h : PTm n}

theorem pure_partner (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (hh : Γ ⊢[PRAAx] lt h (Tuple.total q (dimension r k) f))
    (e : Γ ⊢[PRAAx] Tuple.move false q (dimension r k) f g h ≐ zero)
    (a : Γ ⊢[PRAAx] pure q r k f g) : Γ ⊢[PRAAx] pure q r k f h := by
  have b := pure_inverse hq hg a
  have eq := (Tuple.move_congr true q _ _ (.eqRefl g) e.eqSymm).eqTrans (Tuple.undo_move false hq hg hh)
  ipra_rw [eq] at b using [subst_pure]
  exact b

theorem phase_lt (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (a : Γ ⊢[PRAAx] pure q r k f g) :
    Γ ⊢[PRAAx] lt (rankPhase q r k f g) q :=
  lt_congr (phase_pair hq hg a).eqSymm (.eqRefl _) (pair_lt _ _ _ _ _ hq)

theorem rankPhase_congr (q r k f : PTm n) (e : Γ ⊢[PRAAx] g ≐ h) :
    Γ ⊢[PRAAx] rankPhase q r k f g ≐ rankPhase q r k f h := by
  ipra_rw [e] using [subst_rankPhase]

theorem phase_partner_zero (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (hh : Γ ⊢[PRAAx] lt h (Tuple.total q (dimension r k) f))
    (e : Γ ⊢[PRAAx] Tuple.move false q (dimension r k) f g h ≐ zero)
    (a : Γ ⊢[PRAAx] pure q r k f g) (b : Γ ⊢[PRAAx] pure q r k f h)
    (z : Γ ⊢[PRAAx] rankPhase q r k f g ≐ zero) :
    Γ ⊢[PRAAx] rankPhase q r k f h ≐ zero := by
  have prod := phase_mul hq hg hh a b
  have back := (rankPhase_congr q r k f e).eqTrans (phase_zero _ _ _ hq)
  exact (Euler.rem_small hq (phase_lt hq hh b)).eqSymm.eqTrans
    ((congrAp2 remF ((zero_add _).eqSymm.eqTrans (congrAdd z.eqSymm (.eqRefl _))) (.eqRefl _)).eqTrans
      (prod.eqSymm.eqTrans back))

#print axioms pure_partner
#print axioms phase_partner_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
