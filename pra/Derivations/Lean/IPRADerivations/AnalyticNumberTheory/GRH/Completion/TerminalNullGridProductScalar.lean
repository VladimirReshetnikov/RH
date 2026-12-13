import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentOrdered

/-! Cancel the exponential scalar in the coefficient test. It suffices to pay one unit per chosen factor and the common mass. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GridProduct

open_ipra
open LeanProofs.IPRA.Analysis
open RationalPrimeValuation (nonzero subst_nonzero value_multiply subst_value)
open RationalArithmetic (multiply subst_multiply)
open PolynomialBisection (zle_add zle_congr zle_refl)
open Primes (prime)
local notation "ν" => RationalPrimeValuation.value

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pays (p u r i y : PTm n) :=
  nonzero y ⟶ zle (ν p r + ZT.ofNat i) (ZT.ofNat u + ν p y)
ipra_subst pays [subst_nonzero,subst_value]

theorem include_scalar (p u r i y D I : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] pays p u r i y) :
    let c := TerminalJetExponential.scalar p D I i
    Γ ⊢[PRAAx] nonzero (multiply c y) ⟶
      zle (ν p r + orderCost p D I i) (ZT.ofNat u + ν p (multiply c y)) := by
  intro c
  ipra_enter [live] with [hp,h]
  have pair := TerminalIndexedFactors.factors c y live
  have e := (value_multiply p c y hp pair.andE₁ pair.andE₂).andE₂
  refine zle_congr ?_ ?_ (zle_add (h.impE pair.andE₂) (zle_refl (ν p c)))
  · unfold orderCost c
    simp only [ZT.toZ_add, _root_.add_assoc]
  · rw [ZT.toZ_add, ZT.toZ_add, ZT.toZ_add, ZT.toZ_eq e, ZT.toZ_add]
    ring

theorem pays_of_split (p u r i y : PTm n)
    (mass : Γ ⊢[PRAAx] zle (ν p r) (ZT.ofNat u))
    (factor : Γ ⊢[PRAAx] nonzero y ⟶ zle (ZT.ofNat i) (ν p y)) :
    Γ ⊢[PRAAx] pays p u r i y :=
  .impI (zle_add mass.wk (factor.wk.impE Prf.hyp0))

#print axioms include_scalar
#print axioms pays_of_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GridProduct
