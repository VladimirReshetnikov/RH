import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossAllowance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossTest

/-! Use two rectangular rational polynomial tables as the data of a
completed determinant. The determinant matrix, solver queries and both
completion samples are computed from these tables. The two inverses
and the finite norm inspections suffice for the archimedean estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossPair

open_ipra
open TerminalCrossCertificate (Model Witness)
open TerminalCrossGram (gram)
open TerminalCrossGrid (table comparisons)
open TerminalOriginalPrimeExponent (SourceData)

structure Data where
  F : PTm 1
  degree : PTm 1
  P : PTm 1
  Q : PTm 1
  d : PTm 1
  h : PTm 1
  k : PTm 1
  power : PTm 1
  denominator : PTm 1
  weights : SourceData
  derivativeInverse : PTm 1
  scalarInverse : PTm 1
  e : ZT 1

namespace Data

variable {Γ : List (Fm PTm 1)} (a : Data)

def model : Model :=
  ⟨a.F,a.degree,gram a.P a.Q a.d a.h a.k,a.k,a.d+a.d,a.power,a.denominator,a.weights⟩

def basis : Witness :=
  ⟨a.derivativeInverse,a.scalarInverse,zero,a.h,one,one,zero,ZT.ofNat zero,a.e⟩

def tests := a.model.tests a.basis

def roots (r : PTm 1) (b : ZT 1) :=
  let z := a.model.norm.ceiling r b
  let s := a.model.sample a.basis
  let K := a.model.error s
  z.sampleRoots s.P s.Q (z.margin s.U s.V K) K

def witness (r : PTm 1) (b : ZT 1) : Witness :=
  { a.basis with T := table a.P a.Q a.d a.h a.k (a.roots r b) a.degree }

def selected (r : PTm 1) (b : ZT 1) :=
  TerminalCrossAllowance.cap r (monus a.k r) (a.model.norm.ceiling r b).exponent a.e

def rows (r : PTm 1) (b : ZT 1) (p : PTm 1) :=
  le one a.h ⋏ le r a.k ⋏ TerminalCrossTest.table (a.witness r b).T
    a.h one one a.k r a.denominator p a.degree (a.selected r b) a.e

theorem observations (r : PTm 1) (b : ZT 1) (p : PTm 1) (h : Γ ⊢[PRAAx] a.rows r b p) :
    Γ ⊢[PRAAx] a.model.observations (a.model.fullPrice (a.witness r b) r b) r b := by
  let z := a.model.norm.ceiling r b
  let s := a.model.sample a.basis
  let K := a.model.error s
  let t := z.sampleClock (z.margin s.U s.V K) K
  refine a.model.observed _ _ p _ ?_
  exact .andI (le_refl one) (.andI h.andE₁ (.andI h.andE₂.andE₁ (.andI h.andE₂.andE₂
    (comparisons a.P a.Q a.d a.h a.k (a.roots r b) a.degree t))))

theorem at_price (r : PTm 1) (b : ZT 1) (p : PTm 1) (hr : Γ ⊢[PRAAx] le one r)
    (guards : Γ ⊢[PRAAx] (a.model.norm.ceiling r b).guards)
    (tested : Γ ⊢[PRAAx] a.tests) (inspected : Γ ⊢[PRAAx] a.rows r b p) :
    Γ ⊢[PRAAx] (a.model.norm.ceiling r b).nonzero ⋏ (a.model.norm.ceiling r b).determinant :=
  a.model.at_price (a.witness r b) r b hr guards tested (a.observations r b p inspected)

#print axioms observations
#print axioms at_price

end Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossPair
