import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaAbsorb

/-! Use one clearing power for all terms through a specified order. -/

set_option autoImplicit false
set_option maxHeartbeats 1830000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open TerminalJetExponential (divisor subst_divisor factorialCost subst_factorialCost
  scales rootExponent subst_rootExponent)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueScalar (scalar_vector_multiply)

variable {Γ : List (Fm PTm 1)}

/-- One coefficient of the truncated exponential after clearing by p^d.
A contains the coefficients of powers of the residual series, after
removing the factor X^I from the error. -/
def clearedError (p k F R S X I d : PTm 1) (A : PTm 2) : PTm 2 :=
  let q := Syn.shift (pw p k)
  let m := var 0
  let mul := monicMul q (Syn.shift F) (Syn.shift R) (Syn.shift S)
  let power := monicPower q (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift X)
  scalarVector q (Syn.shift F) (scalarResidue (Syn.shift p) (Syn.shift k)
    (expRatio (Syn.shift p) (Syn.shift d) m))
    (mul (power ((Syn.shift p + one)*m)) (mul (power (Syn.shift I*m)) A))

def integralError (p k F R S X U C : PTm 1) (A : PTm 2) : PTm 2 :=
  monicMul (Syn.shift (pw p k)) (Syn.shift F) (Syn.shift R) (Syn.shift S)
    (correction (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift R) (Syn.shift S)
      (Syn.shift X) (Syn.shift U) (Syn.shift C) (var 0)) A

theorem absorb_through (p k F R S X U D I C d H : PTm 1) (A : PTm 2)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] monicPower (pw p k) F R S X D ≐ scalarVector (pw p k) F p U)
    (h : Γ ⊢[PRAAx] le (H+H) d) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ H)) ⟶
      clearedError p k F R S X I d A ≐ scalarVector (Syn.shift (pw p k)) (Syn.shift F)
        (Syn.shift (pw p d)) (integralError p k F R S X U C A)) := by
  ipra_enter [hm] with [hp,hs,hq,hF,hR,root,h] using [subst_prime,TerminalJetExponential.subst_scales,
    subst_monicPower,subst_scalarVector,pw]
  have bound := Common.le_of_lt_succ hm
  have cost := le_congr (TerminalJetExponential.divisor_value _ _ hp) (.eqRefl _)
    (le_trans (divisor_cost_double _ _ hp) (le_trans (add_le_add₂ bound bound) h))
  have e := absorb _ _ _ _ _ _ _ _ _ _ _ _ A hp hs hq hF hR root cost
  simpa only [clearedError,integralError,Syn.shift,pw,subst_ap2] using e

#print axioms absorb_through

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
