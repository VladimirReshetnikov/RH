import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullStraightPrograms

/-! The product over sites of the original retained evaluations
agrees with the product of the local basis expansions in the lifted ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1780000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open HeckeColengthResidueSums (weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthPackedMinor (width)
open Primes (prime)
open Valuation (val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero)
open TerminalSourceFamilyTable (horizon)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def retainedProduct (H w : PTm 1) :=
  liftedProduct (a.retainedBody H w) a.p a.degree a.S H a.Q (var 0 : PTm 1)

def straightProduct (H w : PTm 1) :=
  liftedProduct (a.straightBody H w) a.p a.degree a.S H a.Q (var 0 : PTm 1)

theorem whole_word (g : Generated M x) (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x))
    (H w : PTm 1) (fit : a.fullFits w ∈ theory M x) :
    (a.retainedProduct H w ≐ a.straightProduct H w) ∈ theory M x := by
  have nil : Uses (theory M x) [] := by simp [Uses]
  have point : Fm.all (lt (var 0) (Syn.shift a.Q) ⟶
      inst2 (a.retainedBody H w) (var 0) (Syn.shift (var 0 : PTm 1)) ≐
        inst2 (a.straightBody H w) (var 0) (Syn.shift (var 0 : PTm 1))) ∈ theory M x := by
    rw [all_iff g]
    simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_inst2,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero]
    intro s hs
    change lt s a.Q ∈ theory M x at hs
    rw [retained_body_at,straight_body_at]
    have ctx := prepend fit (prepend hs nil)
    exact a.retained_at_site g hp ok H s _ hs (close (maximal M x) ctx
      (retained_digit a.Q a.fullBase a.records w s (item ctx 0) (item ctx 1)))
  have use := prepend point nil
  apply close (maximal M x) use
  apply HeckeColengthResidueAlgebra.product_fold_congr_bounded (a.retainedBody H w) (a.straightBody H w)
  exact item use 0

#print axioms whole_word

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
