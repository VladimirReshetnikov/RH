import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetSurplus

/-! Test only nonzero raw terms. The polynomial comparison may pad any column by zeros. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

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

open RationalArithmetic (multiply)
open Blend (covers subst_covers)
open RawOrder (multiplier)

variable {Γ : List (Fm PTm 1)}

private theorem change_term (p u R x y : PTm 1)
    (eq : Γ ⊢[PRAAx] x ≐ y) (hy : Γ ⊢[PRAAx] covers p u y R) :
    Γ ⊢[PRAAx] covers p u x R := by
  ipra_rw [eq] using [subst_covers]
  exact hy

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def rawTerm (D I d f w c : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  nonzero c ∈ Ω → ∃ l s q r e y X : PTm 1,
    (c ≐ multiply (multiplier a.p l s q) X) ∈ Ω ∧
    (d ≐ D*s+r) ∈ Ω ∧ (D*q+r ≐ (a.p+one)*l+e) ∈ Ω ∧
    le (I*l + D*f) (e + D*(w+y)) ∈ Ω ∧
    (nonzero X ⟶ zle (ZT.ofNat y) (ν a.p X)) ∈ Ω

theorem raw_term_covers (g : Generated M x) (E V A B m b D I W w : PTm 1)
    (hp : prime a.p ∈ theory M x) (hb : le b a.N ∈ theory M x)
    (shape : setup (records a.records E V (matrices a D I A) (powers a.p W a.Q b) m a.Q b)
      a.records a.Q ∈ theory M x)
    (base : bases a A B (theory M x))
    (charge : le (fillingCharge a W V) w ∈ theory M x) (num : fitsCounts a V (theory M x))
    (K d c : PTm 1) (scale : TerminalJetExponential.scales a.p D I K ∈ theory M x)
    (data : rawTerm a D I d (fillingCharge a W V) w c (theory M x)) :
    let T := records a.records E V (matrices a D I A) (powers a.p W a.Q b) m a.Q b
    covers a.p (a.shift D I d w) c (Blend.mass a T) ∈ theory M x := by
  intro T
  by_cases hc : nonzero c ∈ theory M x
  · obtain ⟨l,s,q,r,e,y,X,eq,deg,ord,raw,price⟩ := data hc
    have pay := (covered_with_charges a g E V A B m b D I W w hp hb shape base charge num
      K d l s q r e y X scale deg ord raw price).2
    have ctx := prepend eq (prepend pay (by simp [Uses] : Uses (theory M x) []))
    exact close (maximal M x) ctx (change_term _ _ _ _ _ (item ctx 0) (item ctx 1))
  · exact fun h => (hc h).elim

#print axioms raw_term_covers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
