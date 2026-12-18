import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeCyclicEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeRatioRows

/-! # Both ramified rows from the paired evaluations

The same two level orders work for the reciprocal reference value
inside each main pair and for the additional 5m values. The prime
used in the local inequality can differ at every slot. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.RationalDivision (reciprocal)
open LeanProofs.IPRA.Analysis.RationalProductValues (pairedOrder subst_pairedOrder)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (Evaluation Scale atIndex at_index indexed)

variable {Γ : List (Fm PTm 1)} {m n q p : PTm 1} {u w : PTm 2} {A B : Evaluation}

theorem two_allowances (S : Scale)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (aux : indexed Γ m ⊢[PRAAx] A.tests (reciprocal u) (atIndex q) (atIndex p)
      (num 4) (atIndex n) S.index.N S.index.c)
    (ram : indexed Γ m ⊢[PRAAx] B.tests w (atIndex q) (atIndex p)
      (num 4) (num 5*atIndex m) S.index.N S.index.c) :
    indexed Γ m ⊢[PRAAx] twoAllowances S u w (pairedOrder q p (num 4)) m n := by
  have q' : indexed Γ m ⊢[PRAAx] le two (atIndex q) := by
    simpa only [atIndex,scalarAt,subst_le,two,one,PTm.subst_succ,PTm.subst_zero] using at_index m hq
  have p' : indexed Γ m ⊢[PRAAx] le two (atIndex p) := by
    simpa only [atIndex,scalarAt,subst_le,two,one,PTm.subst_succ,PTm.subst_zero] using at_index m hp
  have code : atIndex (pairedOrder q p (num 4)) = pairedOrder (atIndex q) (atIndex p) (num 4) := by
    simp only [atIndex,scalarAt,subst_pairedOrder,PTm.subst_num]
  unfold twoAllowances
  rw [code]
  exact .andI (A.local_tests q' p' aux) (B.local_tests q' p' ram)

theorem two_of_observations (S : Scale) {U V k l : PTm 2}
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (aux : indexed Γ m ⊢[PRAAx] A.observations U k (reciprocal u) (atIndex q) (atIndex p)
      (atIndex n) S.index.N S.index.c)
    (ram : indexed Γ m ⊢[PRAAx] B.observations V l w (atIndex q) (atIndex p)
      (num 5*atIndex m) S.index.N S.index.c) :
    indexed Γ m ⊢[PRAAx] twoAllowances S u w (pairedOrder q p (num 4)) m n := by
  have q' : indexed Γ m ⊢[PRAAx] le two (atIndex q) := by
    simpa only [atIndex,scalarAt,subst_le,two,one,PTm.subst_succ,PTm.subst_zero] using at_index m hq
  have p' : indexed Γ m ⊢[PRAAx] le two (atIndex p) := by
    simpa only [atIndex,scalarAt,subst_le,two,one,PTm.subst_succ,PTm.subst_zero] using at_index m hp
  exact two_allowances S hq hp (A.tests_of_observations U k q' p' aux)
    (B.tests_of_observations V l q' p' ram)

#print axioms two_of_observations
#print axioms two_allowances

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
