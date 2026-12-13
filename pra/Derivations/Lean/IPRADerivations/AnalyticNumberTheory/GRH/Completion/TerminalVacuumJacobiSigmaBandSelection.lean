import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaBandOrbit

/-! A single primitive recursive exponent takes every nonintegral signed coordinate to the middle third of its period. -/

set_option autoImplicit false
set_option maxHeartbeats 150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandSelection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open TerminalVacuumJacobiSigmaDoubleClock (times)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (euclidean remainder quotient)
open TerminalVacuumJacobiSigmaBandScale (level reach middle)
open TerminalVacuumJacobiSigmaBandOrbit (band low high)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shorter (r s : PTm n) := monus r (monus r s)
def length (N : PTm n) (a : ZT n) := shorter (remainder a N) (monus N (remainder a N))
def exponent (N : PTm n) (a : ZT n) := level N (length N a)

theorem hit (N : PTm n) (a : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (hn : Γ ⊢[PRAAx] le one (remainder a N)) :
    Γ ⊢[PRAAx] band N (times (exponent N a) a) := by
  let r := remainder a N
  let s := monus N r
  let x := shorter r s
  have ht : Γ ⊢[PRAAx] lt r N := (euclidean a N hN).andE₂
  have eq : Γ ⊢[PRAAx] N ≐ r+s := eq_add_of_le (le_of_lt ht)
  refine .orE (le_total r s) ?_ ?_
  · have small : (le r s) :: Γ ⊢[PRAAx] le r s := Prf.hyp0
    have e : (le r s) :: Γ ⊢[PRAAx] x ≐ r :=
      (congrMonus (.eqRefl r) small).eqTrans (monus_zero r)
    have hs : (le r s) :: Γ ⊢[PRAAx] le (two*r) (r+s) := by ipra_le sl small
    exact low N x a hN.wk (le_congr (.eqRefl _) e.eqSymm hn.wk)
      (le_congr (congrMul (.eqRefl _) e.eqSymm) eq.wk.eqSymm hs) e.eqSymm
  · have small : (le s r) :: Γ ⊢[PRAAx] le s r := Prf.hyp0
    have e : (le s r) :: Γ ⊢[PRAAx] x ≐ s := Common.monus_monus_of_le small
    have hs : (le s r) :: Γ ⊢[PRAAx] le (two*s) (r+s) := by ipra_le sl small
    have t : Γ ⊢[PRAAx] le (succ r) (r+s) := le_congr (.eqRefl _) eq ht
    have big : Γ ⊢[PRAAx] le one s := by ipra_le sl t
    exact high N x a hN.wk (le_congr (.eqRefl _) e.eqSymm big.wk)
      (le_congr (congrMul (.eqRefl _) e.eqSymm) eq.wk.eqSymm hs)
      (eq.wk.eqTrans (congrAdd (.eqRefl r) e.eqSymm))

#print axioms hit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandSelection
