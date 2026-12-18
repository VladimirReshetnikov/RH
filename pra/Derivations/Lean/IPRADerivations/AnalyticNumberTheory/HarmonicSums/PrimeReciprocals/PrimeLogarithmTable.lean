import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimeLogarithmColumn
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RationalPrimeProductHeight
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmHarmonic

/-! # Signed prime tables on a common harmonic mesh

Only prime rows carrying a nonzero exponent require a denominator
horizon. The unsigned total controls the cost of approximating both
signs, even when there is cancellation in the signed weight.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open FactorVector (subst_isP)
open Harmonic (S)
open Primes (prime)
open PrimeRemainderHarmonicBound (logNum)
open Products (fact)
open RationalHarmonicInterval (horizon)
open RationalPrimeProductHeight (signedCap)
open Valuation (isP)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace TerminalHarmonicRow

def weight (M L i e : PTm n) := e*logNum M (fact L) i

ipra_subst weight [logNum, S]

end TerminalHarmonicRow

namespace TerminalHarmonicProduct

open TerminalHarmonicRow (weight subst_weight)

def body (e : PTm 2) : PTm 2 :=
  weight (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0) (inst2 e (var 0) (fstT (var 1)))

def amount (e : PTm 2) (M L N z : PTm n) :=
  ap2 (sumF (body e)) N (pairT z (pairT M L))

def mass (e : PTm 2) (N z : PTm n) := ap2 (sumF e) N z

ipra_subst amount
ipra_subst mass

theorem body_at (e : PTm 2) (M L i z : PTm n) :
    Γ ⊢[PRAAx] inst2 (body e) i (pairT z (pairT M L)) ≐ weight M L i (inst2 e i z) := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT z (pairT M L)] (body e) ≐ _
  have read := snd_pair (Γ := Γ) z (pairT M L)
  ipra_congr (weight (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [read.fstE, read.sndE, .eqRefl i,
      congrInst2 e (.eqRefl i) (fst_pair z (pairT M L))] using [body,subst_weight,subst_inst2]

#print axioms body_at

end TerminalHarmonicProduct

namespace TerminalPlaceLog

open TerminalHarmonicProduct (amount mass)

def up (T i : PTm n) := isP i*(signedCap T i).pos
def down (T i : PTm n) := isP i*(signedCap T i).neg
def positive : PTm 2 := up (var 1) (var 0)
def negative : PTm 2 := down (var 1) (var 0)

ipra_subst up [subst_isP, signedCap]
ipra_subst down [subst_isP, signedCap]

def ready (T M L i : PTm n) := prime i ⟶
  le one ((signedCap T i).pos+(signedCap T i).neg) ⟶ le (horizon i one M) L

def support (T C M L : PTm n) := Fm.all (lt (var 0) (Syn.shift C) ⟶
  ready (Syn.shift T) (Syn.shift M) (Syn.shift L) (var 0))

def weight (T C M L : PTm n) : ZT n :=
  ⟨amount positive M L C T, amount negative M L C T⟩

def total (T C : PTm n) := mass positive C T+mass negative C T

end TerminalPlaceLog
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
