import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetActual

/-! A sufficient raw order test with no determinant terms. The
filling charge and the raw exponential share the same total allowance. -/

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

theorem charge_reserve (V D I t c W w l e y : PTm n)
    (cost : Γ ⊢[PRAAx] le (V*D*c) (I*t))
    (charge : Γ ⊢[PRAAx] le W w)
    (raw : Γ ⊢[PRAAx] le (I*l + D*W) (e + D*(w+y))) :
    Γ ⊢[PRAAx] remaining V D I l e t w (c+W) y := by
  refine read_slack _ _ _ _ _ _ _ _ _ (bill _ _ _ _ _ _ _ cost charge) ?_
  unfold RawOrder.budget
  ipra_le 𝔞 V * sl raw + sl cost

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem frame_reserve (g : Generated M x) (E V A m b D I W w : PTm 1)
    (hp : prime a.p ∈ theory M x) (hb : le b a.N ∈ theory M x)
    (shape : setup (records a.records E V (matrices a D I A) (powers a.p W a.Q b) m a.Q b)
      a.records a.Q ∈ theory M x)
    (charge : le (fillingCharge a W V) w ∈ theory M x) (num : fitsCounts a V (theory M x))
    (hd : le one D ∈ theory M x) (l e y : PTm 1)
    (raw : le (I*l + D*fillingCharge a W V) (e + D*(w+y)) ∈ theory M x) :
    remaining (pw a.p a.J) D I l e a.cost w (fee a (fees a D I) W V) y ∈ theory M x := by
  have cost := determinant_bound a g E V (matrices a D I A) (powers a.p W a.Q b) m b D I
    (fees a D I) hb shape (frame_rates a D I hp hd) num
  have ctx := prepend cost (prepend charge (prepend raw (by simp [Uses] : Uses (theory M x) [])))
  exact close (maximal M x) ctx (charge_reserve _ _ _ _ _ _ _ _ _ _ (item ctx 0) (item ctx 1) (item ctx 2))

theorem covered_with_charges (g : Generated M x) (E V A B m b D I W w : PTm 1)
    (hp : prime a.p ∈ theory M x) (hb : le b a.N ∈ theory M x)
    (shape : setup (records a.records E V (matrices a D I A) (powers a.p W a.Q b) m a.Q b)
      a.records a.Q ∈ theory M x)
    (base : bases a A B (theory M x))
    (charge : le (fillingCharge a W V) w ∈ theory M x) (num : fitsCounts a V (theory M x))
    (K d l s q r e y X : PTm 1)
    (scale : TerminalJetExponential.scales a.p D I K ∈ theory M x)
    (degree : (d ≐ D*s+r) ∈ theory M x)
    (order : (D*q+r ≐ (a.p+one)*l + e) ∈ theory M x)
    (raw : le (I*l + D*fillingCharge a W V) (e + D*(w+y)) ∈ theory M x)
    (price : (nonzero X ⟶ zle (ZT.ofNat y) (ν a.p X)) ∈ theory M x) :
    let G := matrices a D I A
    let C := powers a.p W a.Q b
    let T := records a.records E V G C m a.Q b
    Blend.blocks a V G C (theory M x) ∧
      Blend.covers a.p (a.shift D I d w)
        (RationalArithmetic.multiply (RawOrder.multiplier a.p l s q) X) (Blend.mass a T) ∈ theory M x :=
  covered_frames a g E V A B m b D I W w hp hb shape base charge num K d l s q r e y X
    scale degree order (frame_reserve a g E V A m b D I W w hp hb shape charge num scale.1 l e y raw) price

#print axioms charge_reserve
#print axioms frame_reserve
#print axioms covered_with_charges

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
