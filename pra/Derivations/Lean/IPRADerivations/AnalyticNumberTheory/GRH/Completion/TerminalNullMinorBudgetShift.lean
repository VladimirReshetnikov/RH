import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetSlack
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRawOrderValue

/-! Recover the advertised shift inequality on the actual mass.
Alternatively the full unrounded slack can pay a raw series coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open MinorSource (records)
open MinorSite (count)
open MinorAxis (setup)
open Primes (prime)
open RationalPrimeValuation (nonzero subst_nonzero subst_value)
open Blend (realNonzero subst_realNonzero)
local notation "ν" => RationalPrimeValuation.value

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem covered (p J D I K d l s q r g t w a y R X : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (scale : Γ ⊢[PRAAx] TerminalJetExponential.scales p D I K)
    (mass : Γ ⊢[PRAAx] zle (ν p R) (ZT.ofNat a))
    (h : Γ ⊢[PRAAx] le (pw p J*D*a) (I*t + pw p J*D*w))
    (degree : Γ ⊢[PRAAx] d ≐ D*s + r)
    (order : Γ ⊢[PRAAx] D*q + r ≐ (p+one)*l + g)
    (raw : Γ ⊢[PRAAx] remaining (pw p J) D I l g t w a y)
    (price : Γ ⊢[PRAAx] nonzero X ⟶ zle (ZT.ofNat y) (ν p X)) :
    Γ ⊢[PRAAx] Blend.covers p (shiftPrice p J D I d w t)
      (RationalArithmetic.multiply (RawOrder.multiplier p l s q) X) R :=
  RawOrder.covered p _ l s q a y R X hp mass
    (RawOrder.rounded_bound p J D I K d l s q r g t w a y hp scale degree order
      (apply_slack _ _ _ _ _ _ _ _ _ h raw)) price

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem mass_shift (g : Generated M x) (E V G C m b D I t W w : PTm 1)
    (hp : prime a.p ∈ theory M x) (hb : le b a.N ∈ theory M x)
    (shape : setup (records a.records E V G C m a.Q b) a.records a.Q ∈ theory M x)
    (h : costs a V G C t W (theory M x)) (charge : le (fillingCharge a W V) w ∈ theory M x)
    (rate : rates a D I t (theory M x)) (num : fitsCounts a V (theory M x))
    (hd : le one D ∈ theory M x) (d : PTm 1) :
    let T := records a.records E V G C m a.Q b
    zle (ν a.p (Blend.mass a T) + ZT.ofNat (quo d D)) (ZT.ofNat (a.shift D I d w)) ∈ theory M x := by
  intro T
  have value := mass_price a g E V G C m b t W hp h
  have cost := determinant_bound a g E V G C m b D I t hb shape rate num
  have ctx := prepend hp (prepend hd (prepend cost (prepend charge (prepend value
    (by simp [Uses] : Uses (theory M x) [])))))
  exact close (maximal M x) ctx (reserve_value a.p a.J D I d w (detCost a t V) a.cost (Blend.mass a T)
    (fillingCharge a W V) (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 4).andE₂)

#print axioms covered
#print axioms mass_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
