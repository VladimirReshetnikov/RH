import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisMeasurement
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeasuredReadout

/-! # The class measurement as a local readout -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Measurement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalCyclicAction (gaugeBody)
open RationalLocalClearing (Readout)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Measurement n)

def toReadout (p m N : PTm n) : Readout n :=
  ⟨a.frame p, a.forward, a.back, gaugeBody, pairT (a.frame p) (pairT m (a.actions N))⟩

theorem readout_checks {U : PTm 2} {p R L m N y : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] a.checks U p R L m N y) :
    Γ ⊢[PRAAx] (a.toReadout p m N).checks U p R L m N y := by
  have frame := a.measured_frame hp h
  unfold checks at h
  ipra_rcases h as ⟨_,_,_,_,_,_,_,maps⟩
  exact .andI frame.andE₁ (.andI frame.andE₂ maps)

#print axioms readout_checks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Measurement
