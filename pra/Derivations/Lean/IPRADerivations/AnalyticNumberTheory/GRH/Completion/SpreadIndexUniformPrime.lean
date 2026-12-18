import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexScheduledConstants
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUniformLocal

/-! # Uniform corrections at the prime and input binders

One cutoff for the two primary prices suffices. At every prime use
the corresponding pair of signed corrections, even when the prime
lies outside the cutoff of the determinant test. -/

set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 14900

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.BasisExponents

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalLocalClearing (Readout)
open RationalMatrixAlgebra (matMul subst_matMul)
open RationalPrimeValuation (value)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalIndexSplit (scalar)
open TerminalLatticeCyclic (normalized)
open TerminalLatticeSample (fixed)
open TerminalTraceGram (Data)
open TerminalWeightedPair (atInput)
open private SpreadRamifiedIndex.OrbitWitness.read_range from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexScheduledConstants

variable {Γ : List (Fm PTm 2)} (a : Data 1) (L r C : PTm 1) (z j : ZT 2) (N : PTm 1)

def corrected :=
  let X := leftAmount a L r z j N
  let Y := rightAmount a L r z j N
  fixed (uniformTrace a L r X Y) (a.basisCut (uniformCut a L r X Y) r C) r

def correction :=
  uniformChange a L r C (leftAmount a L r z j N) (rightAmount a L r z j N) (var 0) (var 1) z

theorem uniform_prime (R H : PTm 1) {t : Readout 2} {U m y d : PTm 2}
    (hp : Γ ⊢[PRAAx] prime (var 0))
    (hm : Γ ⊢[PRAAx] le one (Syn.shift a.degree))
    (hf : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients (var 0)
      (scalarAt (normalized a.generator a.degree) (var 1)) (scalarAt a.degree (var 1)))
    (hh : Γ ⊢[PRAAx] le one (Syn.shift a.rows)) (hk : Γ ⊢[PRAAx] le one (Syn.shift r))
    (hr : Γ ⊢[PRAAx] le (Syn.shift r) (Syn.shift a.columns))
    (target : Γ ⊢[PRAAx] t.checks U (var 0) (Syn.shift R) (Syn.shift H) (Syn.shift a.support) m y)
    (hg : Γ ⊢[PRAAx] (gammaRange a L r).shift) (ranges : Γ ⊢[PRAAx] (primaryRanges a L).shift)
    (price : Γ ⊢[PRAAx] zle (value (var 0) (inverse a t (var 0) (var 1))) j)
    (out : Γ ⊢[PRAAx] le (Syn.shift N) (var 0) ⟶ primaryTests a L r (var 0) (var 1) z j d) :
    let D := atInput (corrected a L r C z j N) (var 1)
    let W := matMul R C H a.support r
    Γ ⊢[PRAAx] (correction a L r C z j N).clears D (var 0) (scalar (var 0) z)
      (Syn.shift W) (Syn.shift H) (scalarAt r (var 1)) := by
  intro D W
  let X := leftAmount a L r z j N
  let Y := rightAmount a L r z j N
  have limits := uniform_limits a L r z j N hp out
  have at_one (F : PTm 1) : scalarAt F (var 1 : PTm 2) = Syn.shift F :=
    TerminalWeightedWitness.read F
  have h := uniform_at a L r C X Y (x := var 1) (U := U) (R := Syn.shift R)
    (H := Syn.shift H) (N := m) (y := y) (t := t) (z := z) hp (by rw [at_one]; exact hm) hf
    (by rw [at_one]; exact hh) (by rw [at_one]; exact hk) (by rw [at_one,at_one]; exact hr)
    (by rw [at_one]; exact target) (SpreadRamifiedIndex.OrbitWitness.read_range hg)
    (SpreadRamifiedIndex.OrbitWitness.read_range ranges) price
    (by rw [at_one]; exact limits.andE₁) (by rw [at_one]; exact limits.andE₂)
  have e : Syn.shift W = matMul (Syn.shift R) (Syn.shift C) (Syn.shift H)
      (Syn.shift a.support) (Syn.shift r) := by simp only [W,Syn.shift,subst_matMul]
  dsimp only at h
  rw [at_one C,at_one a.support,at_one r] at h
  rw [e,at_one r]
  exact h

#print axioms uniform_prime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.BasisExponents
