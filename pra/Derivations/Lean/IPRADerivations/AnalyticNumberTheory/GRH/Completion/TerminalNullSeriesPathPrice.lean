import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathOriginal

/-! An exponential-order-i column charges the raw product once per
slot. The exponential scalar itself cancels against the second term
of the common order cost. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalPrimeValuation (nonzero subst_nonzero value_multiply subst_value)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open TerminalJetExponential (scalar)
open PolynomialBisection (zle_add zle_congr zle_refl)
open Primes (prime)
local notation "ν" => RationalPrimeValuation.value
variable {n : ℕ} {Γ : List (Fm PTm n)}

def atomPrice (p u i r y : PTm n) :=
  nonzero y ⟶ zle (ν p r + ZT.ofNat i) (ZT.ofNat u + ν p y)
ipra_subst atomPrice [subst_nonzero,subst_value]

theorem atom_price_scaled (p u D I i r y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] atomPrice p u i r y) :
    let c := scalar p D I i
    Γ ⊢[PRAAx] nonzero (multiply c y) ⟶ zle (ν p r + orderCost p D I i)
      (ZT.ofNat u + ν p (multiply c y)) := by
  intro c
  refine .impI ?_
  have factors := TerminalIndexedFactors.factors c y (Prf.hyp0 (Γ := Γ) (φ := nonzero (multiply c y)))
  have prod := (value_multiply p c y hp.wk factors.andE₁ factors.andE₂).andE₂
  refine zle_congr ?_ ?_ (zle_add (h.wk.impE factors.andE₂) (zle_refl (ν p c)))
  · unfold orderCost
    simp only [ZT.toZ_add,_root_.add_assoc,c]
  · rw [ZT.toZ_add,ZT.toZ_add,ZT.toZ_add,ZT.toZ_eq prod,ZT.toZ_add]
    ring

#print axioms atom_price_scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
