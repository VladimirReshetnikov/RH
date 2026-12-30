import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianShellExpansion
import IPRADerivations.Foundations.VariableBlocks

/-! # Reading the Gaussian amplitudes of a finite observation

The first component of the input specifies the threshold. This lets the
program choose the same shell cutoff, shell clock and entry clocks as
the observation used by the reciprocal. No weight appears in a clock. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianSignedShell

open_ipra

open LeanProofs.IPRA.Foundations.VariableBlocks (start block slot index block_index slot_index)
open GaussianFastValueCut (exponent)
open GaussianNameReciprocal (anchor)
open GaussianRationalConjugation (point)
open GaussianRationalHorner (qmul)
open GaussianShellDecay (decayF decay weightedF)
open GaussianShellSeries (cut tick)
open GaussianShellTable (entry entry_at)
open GaussianWeightedSquare (clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def count (x : PTm n) := cut (fstT x) (anchor one)
def precision (x : PTm n) := tick (fstT x) (anchor one)
def size (len : PTm 2) (x : PTm n) := start len (count x) x
def query (len : PTm 2) (r x : PTm n) := exponent (inst2 len r x) (precision x)

def amplitude (len A a b : PTm 2) (r j x : PTm n) :=
  let y := pairT r x
  decay (inst2 a j y) (inst2 b j y) (clock (query len r x) (inst2 A j y))

def flat (len A a b : PTm 2) : PTm 2 :=
  amplitude len A a b (block len (count (var 1)) (var 0) (var 1))
    (slot len (count (var 1)) (var 0) (var 1)) (var 1)

ipra_subst [count, precision, size, query]
ipra_subst amplitude

theorem flat_at (len A a b : PTm 2) (r j x : PTm n)
    (hr : Γ ⊢[PRAAx] lt r (count x)) (hj : Γ ⊢[PRAAx] lt j (inst2 len r x)) :
    Γ ⊢[PRAAx] inst2 (flat len A a b) (index len r j x) x ≐ amplitude len A a b r j x := by
  simp only [flat,inst2,subst_amplitude,LeanProofs.IPRA.Foundations.VariableBlocks.subst_block,
    LeanProofs.IPRA.Foundations.VariableBlocks.subst_slot,subst_count,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (amplitude len A a b (var 0) (var 1) (var 2) : PTm 3) with
    [block_index len (count x) r j x hr hj,slot_index len (count x) r j x hr hj,.eqRefl x]

def terms (A w a b : PTm 2) := GaussianNamedFiniteSumFamily.body weightedF (entry A w a b)
def args (len : PTm 2) (r x : PTm n) := pairT (query len r x) (pairT r x)
ipra_subst args

theorem term_at (len A w a b : PTm 2) (r j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (terms A w a b) j (args len r x) ≐
      qmul (qmul (point (amplitude len A a b r j x)) (amplitude len A a b r j x))
        (inst2 w j (pairT r x)) := by
  have e := GaussianNamedFiniteSumFamily.term_at (Γ := Γ) weightedF (entry A w a b)
    j (query len r x) (pairT r x)
  rw [entry_at] at e
  exact e.eqTrans (GaussianWeightedSquare.sample_at decayF _ _ _ _)

#print axioms flat_at
#print axioms term_at

end LeanProofs.IPRA.Analysis.GaussianSignedShell
