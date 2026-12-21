import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitUnipotentSlot
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitChainGrading
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitGradedPair
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitDiagonalTrace

/-! # The chain phase is additive on the pure ranks

Read the same phase as the diagonal trace test. The unipotent
lookup recovers the strictly increasing part of each tuple, and
the first-step trace detects just the two linear terms. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open SpreadDualVolume (dimension)
open SpreadSingular (tracePair pair_congr product_congr backStep_identity code_identity code_product)
open SpreadSplit.Dilation (phase at_slot)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r k f g h : PTm n}

def rankPhase (q r k f g : PTm n) :=
  phase q r k f (Tuple.code q (dimension r k) f g)

ipra_subst rankPhase [Dilation.subst_phase,Tuple.subst_code,SpreadDualVolume.subst_dimension]

theorem phase_pair (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (a : Γ ⊢[PRAAx] pure q r k f g) :
    let N := dimension r k
    Γ ⊢[PRAAx] rankPhase q r k f g ≐
      tracePair q N f (chainForm q r k f) (Tuple.code q N f g) := by
  intro N
  exact (pair_affine _ hq (chain_backStep r k f hq)).eqSymm.eqTrans
    (pair_congr _ _ _ (.eqRefl _) (at_slot _ _ _ _ _ (slot_of_pure hq hg a)))

theorem phase_zero (r k f : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] rankPhase q r k f zero ≐ zero := by
  have hd : Γ ⊢[PRAAx] le one (dimension r k) := by ipra_le! using [dimension]
  refine (phase_pair hq (Tuple.total_pos _ _ hq) (pure_zero _ _ _ hq)).eqTrans ?_
  exact (pair_congr _ _ _ (.eqRefl _) ((Tuple.code_zero _ _ hq).eqTrans
    (code_identity _ hq hd))).eqTrans (backStep_identity hq (chain_backStep r k f hq))

theorem phase_mul (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (hh : Γ ⊢[PRAAx] lt h (Tuple.total q (dimension r k) f))
    (a : Γ ⊢[PRAAx] pure q r k f g) (b : Γ ⊢[PRAAx] pure q r k f h) :
    Γ ⊢[PRAAx] rankPhase q r k f (Tuple.move false q (dimension r k) f g h) ≐
      rem (rankPhase q r k f g + rankPhase q r k f h) q := by
  have hd : Γ ⊢[PRAAx] le one (dimension r k) := by ipra_le! using [dimension]
  have u := slot_of_pure hq hg a
  have v := slot_of_pure hq hh b
  have e := (Tuple.code_move false hq hg hh).eqTrans
    ((code_product hq hd (Tuple.code_valid hg) (Tuple.code_valid hh)).eqTrans
      (product_congr _ _ _ (at_slot _ _ _ _ _ u).eqSymm (at_slot _ _ _ _ _ v).eqSymm))
  refine (phase_pair hq (Tuple.move_lt false hq hg hh) (pure_mul hq hg hh a b)).eqTrans ?_
  refine (pair_congr _ _ _ (.eqRefl _) e).eqTrans ?_
  exact pair_affine_product hq hd (layout_lt _ _ _ _ _ _ hq hd) (chain_backStep r k f hq)
    (block_increasing hq u) (block_increasing hq v)

theorem phase_relative (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (hh : Γ ⊢[PRAAx] lt h (Tuple.total q (dimension r k) f))
    (a : Γ ⊢[PRAAx] pure q r k f g) (b : Γ ⊢[PRAAx] pure q r k f h) :
    Γ ⊢[PRAAx] rem (rankPhase q r k f g +
      rankPhase q r k f (Tuple.move true q (dimension r k) f g h)) q ≐ rankPhase q r k f h := by
  refine (phase_mul hq hg (Tuple.move_lt true hq hg hh) a (pure_relative hq hg hh a b)).eqSymm.eqTrans ?_
  have e : Γ ⊢[PRAAx] Tuple.move false q (dimension r k) f g
      (Tuple.move true q (dimension r k) f g h) ≐ h := Tuple.undo_move true hq hg hh
  ipra_rw [e] using [subst_rankPhase]

#print axioms phase_pair
#print axioms phase_zero
#print axioms phase_mul
#print axioms phase_relative

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
