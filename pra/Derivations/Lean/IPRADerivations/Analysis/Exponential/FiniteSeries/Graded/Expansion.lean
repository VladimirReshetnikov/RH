import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.Integral

/-! # Weighted sums of graded exponential terms -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7900

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def expansionData (p W D L X : PTm n) := pairT (pairT p (pairT W D)) (pairT L X)
ipra_subst expansionData

def expansionBody : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  expansionTerm (fstT u) (fstT (sndT u)) (sndT (sndT u))
    (entry (fstT v) (var 0)) (entry (sndT v) (var 0))

theorem expansion_body_at (p W D L X i : PTm n) :
    Γ ⊢[PRAAx] inst2 expansionBody i (expansionData p W D L X) ≐
      expansionTerm p W D (entry L i) (entry X i) := by
  ipra_eval [expansionBody,expansionData,subst_expansionTerm,subst_entry]

def expansionSum (p W D L X N : PTm n) :=
  RationalFiniteSum.sum expansionBody N (expansionData p W D L X)
ipra_subst expansionSum [RationalFiniteSum.subst_sum]

#print axioms expansion_body_at

end LeanProofs.IPRA.Analysis.GradedExponential
