import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftHorizon

/-! Pack the exact site vectors used by the accepted lifted product.
The packed coordinates use the modulus of the lift before its final precision reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorSite (polynomial subst_polynomial degree subst_degree)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cell (p F H J c D B v s : PTm n) := retainedCell p F H J c B D v s
ipra_subst cell

def tableData (p F H J c D B v : PTm n) :=
  pairT (pairT (pairT p F) (pairT H J)) (pairT (pairT c D) (pairT B v))
ipra_subst tableData

def tableBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let d := sndT (sndT (var 1))
  cell (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (fstT d) (sndT d) (var 0)

def table (p F H J c D B v Q : PTm n) :=
  sequence tableBody Q (tableData p F H J c D B v)
ipra_subst table

theorem table_at (p F H J c D B v Q s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (table p F H J c D B v Q) s ≐ cell p F H J c D B v s := by
  refine (sequence_decode tableBody hs).eqTrans ?_
  ipra_eval [tableBody,tableData,subst_cell]

theorem table_slot (p F H J c D B v Q s l : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hl : Γ ⊢[PRAAx] lt l F) :
    let i := digit B v s
    Γ ⊢[PRAAx] entry (entry (table p F H J c D B v Q) s) l ≐
      spacedCoefficient (pw p (succ H)) (siteWeight p J c s)
        (MinorSite.polynomial D s i) (MinorSite.degree D s i) l :=
  (entry_congr (table_at _ _ _ _ _ _ _ _ _ _ hs) (.eqRefl _)).eqTrans
    (polynomial_vector_at _ _ _ _ _ _ hl)

#print axioms table_at
#print axioms table_slot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift
