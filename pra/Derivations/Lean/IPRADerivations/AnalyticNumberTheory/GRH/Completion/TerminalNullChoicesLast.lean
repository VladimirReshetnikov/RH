import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesRead

/-! For a live inner power, read the degree of its last jump. The
other factors and the coupling weight form a p-integral multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append subst_append digit_new digit_before)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalFiniteSum (subst_sum sum_well_formed)
open TerminalJetChain (sum_of_zero)
open GaussianRationalTupleExpansion (choiceBody choiceData choice_body_at subst_choiceData tupleData subst_tupleData)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def chosenSlot (N L t : PTm n) := quo t (pathWidth N L)
def chosenPath (N L t : PTm n) := rem t (pathWidth N L)
ipra_subst chosenSlot
ipra_subst chosenPath

def chosenDegree (p N J L t k : PTm n) :=
  lastJump (pathRadix N L) (chosenPath N L t) (pw p (entry J (chosenSlot N L t))) k
ipra_subst chosenDegree

def chosenValue (p N A J L t k : PTm n) :=
  entry (entry A (chosenSlot N L t)) (chosenDegree p N J L t k)
ipra_subst chosenValue

def chosenMultiplier (p N A J B L t : PTm n) :=
  let a := chosenSlot N L t
  pathMultiplier (entry A a) N (pathRadix N L) (chosenPath N L t) (pw p (entry J a)) (entry B a)
ipra_subst chosenMultiplier

def multiplierRows : PTm 3 :=
  let x := sndT (sndT (var 2))
  let a := fstT (fstT x)
  let b := sndT (fstT x)
  chosenMultiplier (fstT a) (sndT a) (fstT b) (fstT (sndT b)) (sndT (sndT b)) (sndT x) (var 1)

def lastRows : PTm 3 :=
  let x := sndT (sndT (var 2))
  let a := fstT (fstT x)
  let b := sndT (fstT x)
  let R := sndT (fstT (var 2))
  let v := fstT (sndT (var 2))
  chosenValue (fstT a) (sndT a) (fstT b) (fstT (sndT b)) (sndT x) (var 1) (jumpSize R v (var 0))

theorem multiplier_row (p N A J B m R v j t : PTm n) :
    Γ ⊢[PRAAx] inst3 multiplierRows j t (xiWalk p N A J B m R v) ≐
      chosenMultiplier p N A J B (repeatedCount p J m) t := by
  ipra_eval [multiplierRows,xiWalk,walkData,xiRowsData,xiData,subst_chosenMultiplier]

theorem last_row (p N A J B m R v j t : PTm n) :
    Γ ⊢[PRAAx] inst3 lastRows j t (xiWalk p N A J B m R v) ≐
      chosenValue p N A J (repeatedCount p J m) t (jumpSize R v j) := by
  ipra_eval [lastRows,xiWalk,walkData,xiRowsData,xiData,subst_chosenValue,subst_jumpSize]

#print axioms multiplier_row
#print axioms last_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
