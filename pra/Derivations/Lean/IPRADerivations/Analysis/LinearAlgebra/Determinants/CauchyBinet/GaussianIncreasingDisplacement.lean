import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowIncreasing
import IPRADerivations.Core.InductTactics
import IPRADerivations.Foundations.MonusBounds
import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.PairedData

/-! # Displacement of increasing selections

Moving forward by d steps increases the selected index by at least d.
Consequently, in a selection of N indices below b each displacement
lies between zero and b − N. Its sum measures the excess over the
initial segment in the diagonal action on minors. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMinorProjection

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (dg_lt)
open LeanProofs.IPRA.Foundations.MonusBounds (le_monus_of_add_le)
open TerminalRowIncreasing (increasingRows increasing_at)
open TerminalRowMultiplicity (digitRows digit_rows_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P b N i d s : PTm n}

theorem increasing_gap (inc : Γ ⊢[PRAAx] increasingRows P N)
    (hi : Γ ⊢[PRAAx] lt (i+d) N) :
    Γ ⊢[PRAAx] le (entry P i + d) (entry P (i+d)) := by
  ipra_qfind_upto d with (le (entry (Syn.shift P) (Syn.shift i) + var 0)
    (entry (Syn.shift P) (Syn.shift i + var 0)))
  · exact le_congr (add_zero _).eqSymm (entry_congr (.eqRefl P) (add_zero i)).eqSymm (le_refl _)
  · ipra_step [ih, hd] with [inc, hi]
    refine le_congr (add_succ _ _).eqSymm (.eqRefl _) (lt_of_le_of_lt ih ?_)
    exact increasing_at _ _ inc (Order.le_of_eq (add_succ _ _).eqSymm) (lt_of_le_of_lt (add_le_add_left _ hd) hi)

theorem index_le_entry (inc : Γ ⊢[PRAAx] increasingRows P N)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] le i (entry P i) := by
  have h := increasing_gap inc (lt_congr (zero_add i).eqSymm (.eqRefl _) hi)
  exact le_trans (le_add_left _ _) (le_congr (.eqRefl _) (entry_congr (.eqRefl _) (zero_add i)) h)

theorem entry_displacement_le (hb : Γ ⊢[PRAAx] le one b)
    (inc : Γ ⊢[PRAAx] increasingRows (digitRows b N s) N)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (monus (entry (digitRows b N s) i) i) (monus b N) := by
  let j := i + monus N (succ i)
  have hj : Γ ⊢[PRAAx] lt j N := Order.le_of_eq ((succ_add _ _).eqSymm.eqTrans (eq_add_of_le hi).eqSymm)
  have last := lt_congr (digit_rows_at b s hj).eqSymm (.eqRefl _) (dg_lt (Common.pos_of_one_le hb) j s)
  refine le_monus_of_add_le (le_congr ?_ (.eqRefl _) (lt_of_le_of_lt (increasing_gap inc hj) last))
  ipra_lc natEq (eq_add_of_le (index_le_entry inc hi)) - natEq (eq_add_of_le hi)

def offset : PTm 2 := monus (entry (var 1) (var 0)) (var 0)

def displacement (P N : PTm n) : PTm n := ap2 (sumF offset) N P
ipra_subst displacement

theorem offset_at (P i : PTm n) : inst2 offset i P = monus (entry P i) i := by
  simp [inst2,offset]

theorem displacement_le (hb : Γ ⊢[PRAAx] le one b)
    (inc : Γ ⊢[PRAAx] increasingRows (digitRows b N s) N) :
    Γ ⊢[PRAAx] le (displacement (digitRows b N s) N) (N * monus b N) := by
  refine sum_le_uniform_bound offset ?_
  ipra_enter [hi] with [hb,inc]
  rw [offset_at]
  exact entry_displacement_le hb inc hi

def indices : PTm 2 := entry (var 1) (var 0)

def baseline (N : PTm n) : PTm n := ap2 (sumF (var 0 : PTm 2)) N zero
ipra_subst baseline

theorem sum_indices (inc : Γ ⊢[PRAAx] increasingRows P N) :
    Γ ⊢[PRAAx] ap2 (sumF indices) N P ≐ baseline N + displacement P N := by
  refine PairedSum.sum_add_of ?_
  ipra_enter [hi] with [inc]
  rw [offset_at]
  simpa [indices,inst2] using eq_add_of_le (index_le_entry inc hi)

#print axioms increasing_gap
#print axioms index_le_entry
#print axioms entry_displacement_le
#print axioms offset_at
#print axioms displacement_le
#print axioms sum_indices

end LeanProofs.IPRA.Analysis.GaussianMinorProjection
