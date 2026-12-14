import IPRADerivations.Algebra.FiniteSeries.WordLift
import IPRADerivations.Algebra.FiniteSeries.TupleExpansion

/-! # A choice of one raw coefficient table in each row -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.KroneckerDegrees
open Coefficients
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
variable [Coefficients]

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For each outer index j the K inner terms have parameters (j,x). -/
def wordRowData (d U q F K x : PTm n) := wordLiftData d U q F (pairT K x)
omit [Coefficients] in
ipra_subst wordRowData [subst_wordLiftData]

def wordRowBody (g : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  let c := fstT b
  let u := sndT b
  jetSum g (fstT c) (sndT c) (wordBlock (fstT a) (sndT a)) (fstT u)
    (pairT (var 0) (sndT u))

theorem word_row_at (g : PTm 2) (d U q F K x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (wordRowBody g) j (wordRowData d U q F K x) ≐
      jetSum g q F (wordBlock d U) K (pairT j x) := by
  ipra_eval [wordRowBody,wordRowData,wordLiftData,subst_jetSum,subst_wordBlock]

/-- At position i the outer word J prescribes the row. -/
def rowChoiceData (d U q F M J x : PTm n) := wordLiftData d U q F (choiceData M J x)
omit [Coefficients] in
ipra_subst rowChoiceData [subst_wordLiftData,subst_choiceData]

def rowChoiceArg : PTm 2 :=
  let i := fstT (var 1)
  let u := sndT (var 1)
  let a := fstT u
  let b := sndT u
  let c := fstT b
  let w := fstT (sndT b)
  let x := sndT (sndT b)
  let j := digit (fstT w) (sndT w) i
  wordLiftData (fstT a) (sndT a) (fstT c) (sndT c) (pairT j x)

def rowChoice (g : PTm 2) : PTm 2 := inst2 (wordLift g) (var 0) rowChoiceArg

omit [Coefficients] in
theorem row_choice_arg (d U q F M J x i v : PTm n) :
    Γ ⊢[PRAAx] inst2 rowChoiceArg v (pairT i (rowChoiceData d U q F M J x)) ≐
      wordLiftData d U q F (pairT (digit M J i) x) := by
  ipra_eval [rowChoiceArg,rowChoiceData,choiceData,wordLiftData,subst_digit]

theorem row_choice_at (g : PTm 2) (d U q F M J x i v : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowChoice g) v (pairT i (rowChoiceData d U q F M J x)) ≐
      inst2 (wordLift g) v (wordLiftData d U q F (pairT (digit M J i) x)) := by
  rw [rowChoice,inst2,subst_inst2]
  exact congrInst2 (wordLift g) (.eqRefl v) (row_choice_arg d U q F M J x i v)

theorem row_factor_at (g : PTm 2) (d U q F M K J A x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (choiceBody (rowChoice g)) i
        (choiceData K A (rowChoiceData d U q F M J x)) ≐
      wordTable d U q F (inst2 g (digit K A i) (pairT (digit M J i) x)) := by
  refine (choice_at _ _ _ _ _).eqTrans ?_
  exact (row_choice_at _ _ _ _ _ _ _ _ _ _).eqTrans (word_lift_at _ _ _ _ _ _ _)

#print axioms word_row_at
#print axioms row_choice_arg
#print axioms row_choice_at
#print axioms row_factor_at

end LeanProofs.IPRA.Algebra.FiniteSeries
