import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitPrimaryPacket
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryLabels

/-! # An explicit marked packet at one place

All the label, count and weight tests follow from the prime
and degree hypotheses. No field presentation is an input. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
  (tuplePacket tupleData subst_tupleData canonicalData subst_canonicalData canonical_labels)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis.RationalTranslatedRank (budget subst_budget)
open SpreadDualVolume (dimension)
open WordField.Minimal (degreeCode lowerCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d r k M : PTm n}

def marked : PTm 2 := tuplePacket degreeCode lowerCode
def markedData (p d : PTm n) := tupleData p d (canonicalData p d)

ipra_subst markedData [subst_tupleData,subst_canonicalData]

theorem marked_budget (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hd : Γ ⊢[PRAAx] le two (dimension r k)) (hm : Γ ⊢[PRAAx] le one M)
    (eq : Γ ⊢[PRAAx] d ≐ dimension r k) :
    Γ ⊢[PRAAx] budget marked (Tuple.total p d one) (markedData p d) (goodMass p r k one M) := by
  ipra_rw [eq] using [subst_budget,Tuple.subst_total,subst_markedData]
  exact marked_primary_budget hp hd hm (canonical_labels hp (le_trans Common.one_le_two hd))

#print axioms marked_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
