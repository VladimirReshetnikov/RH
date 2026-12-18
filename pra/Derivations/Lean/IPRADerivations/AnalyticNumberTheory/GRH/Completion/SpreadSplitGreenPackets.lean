import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalPackets
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitSingleLabels

/-! # Packet tests for each of the two single-place Green masses

An assignment places each selected label in a packet. Its natural
weight is the square of its Green degree. Only the total function in
each packet must be given over the rationals. -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra
open LeanProofs.IPRA.Analysis.RationalMatrixFamilies (rowBody)
open LeanProofs.IPRA.Analysis.RationalOrthogonalPackets (grouped budget_of_grouping)
open LeanProofs.IPRA.Analysis.RationalTranslatedRank (budget subst_budget)
open SpreadDualVolume (dimension)
open Bessel (rootData singleMass allowedMass goodMass allowedMass_count)
open Labels (goodCount)
open Labels.Primitive (rootTest)

structure LabelPackets (n : ℕ) where
  rows : PTm n
  count : PTm n
  tag : PTm 2
  z : PTm n

namespace LabelPackets

variable {n : ℕ} {Γ : List (Fm PTm n)} (v : LabelPackets n) {m p r k M : PTm n}

def arguments (m : PTm n) := LeanProofs.IPRA.Analysis.RationalOrthogonalPackets.data v.rows v.count m

def tests (T : PTm 2) (p r k M m : PTm n) :=
  let N := dimension r k
  let z := rootData p N
  let a := Labels.Tuples.params (pw p (succ (two*r+k))) (Labels.data p (two*r+k) M) z
  let j := goodCount T p (two*r+k) M one z
  grouped v.tag (Green.table T * Green.table T) v.rows v.count m j v.z (Green.args p N one a)

theorem single_budget {T : PTm 2} (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] v.tests T p r k M m) :
    let z := rootData p (dimension r k)
    let j := goodCount T p (two*r+k) M one z
    Γ ⊢[PRAAx] budget rowBody m (v.arguments m) (singleMass T p r k M j) :=
  budget_of_grouping hm h

theorem allowed_budget (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] v.tests one p r k M m) :
    Γ ⊢[PRAAx] budget rowBody m (v.arguments m) (allowedMass p r k M) := by
  ipra_rw [allowedMass_count] using [subst_budget]
  exact v.single_budget hm h

theorem primitive_budget (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] v.tests (rootTest WordField.evaluation) p r k M m) :
    Γ ⊢[PRAAx] budget rowBody m (v.arguments m) (goodMass p r k one M) :=
  v.single_budget hm h

#print axioms allowed_budget
#print axioms primitive_budget

end LabelPackets
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
