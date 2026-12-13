import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedCoupling
import IPRADerivations.Core.SumTactics

/-! Products of scalar coordinates occurring in a coupling power.
The grade and the number of p factors are added before any reduction
of the root exponent. This includes the empty product. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gradedList (p W D I A Z m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    gradedEquations (Syn.shift p) (Syn.shift W) (Syn.shift D) (Syn.shift I)
      (entry (Syn.shift A) (var 0)) (entry (Syn.shift Z) (var 0)))
ipra_subst gradedList [Syn.subst_shift,Syn.shift_subst,subst_gradedEquations,subst_entry]

theorem graded_list_at (p W D I A Z m i : PTm n)
    (h : Γ ⊢[PRAAx] gradedList p W D I A Z m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] gradedEquations p W D I (entry A i) (entry Z i) := by
  ipra_elim h at i with [hi] using [gradedList,subst_gradedEquations,subst_entry]

private def factorBodyG : PTm 2 :=
  let x := fstT (var 1)
  gradedFactor (fstT x) (sndT x) (entry (sndT (var 1)) (var 0))

private def shiftBodyG : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  gradedShift (fstT x) (fstT y) (sndT x) (entry (sndT y) (var 0))

private def scalarBodyG : PTm 2 :=
  let y := sndT (var 1)
  gradedScalar (fstT (var 1)) (fstT (fstT y)) (sndT (fstT y))
    (entry (fstT (sndT y)) (var 0)) (entry (sndT (sndT y)) (var 0))

def gradedFactors (W I A m : PTm n) :=
  ap2 (sumF factorBodyG) m (pairT (pairT W I) A)

def gradedShifts (W D I A m : PTm n) :=
  ap2 (sumF shiftBodyG) m (pairT (pairT W I) (pairT D A))

def gradeInput (Z m : PTm n) := ap2 (prodF degreeBody) m Z

def gradeOutput (p W I A Z m : PTm n) :=
  ap2 (prodF scalarBodyG) m (pairT p (pairT (pairT W I) (pairT A Z)))

ipra_subst gradedFactors
ipra_subst gradedShifts
ipra_subst gradeInput
ipra_subst gradeOutput

private theorem factors_next (W I A i : PTm n) :
    Γ ⊢[PRAAx] gradedFactors W I A (succ i) ≐
      gradedFactors W I A i + gradedFactor W I (entry A i) := by
  refine (sum_succ' factorBodyG i _).eqTrans (congrAdd (.eqRefl _) ?_)
  ipra_eval [factorBodyG,subst_gradedFactor,subst_entry]

private theorem shifts_next (W D I A i : PTm n) :
    Γ ⊢[PRAAx] gradedShifts W D I A (succ i) ≐
      gradedShifts W D I A i + gradedShift W D I (entry A i) := by
  refine (sum_succ' shiftBodyG i _).eqTrans (congrAdd (.eqRefl _) ?_)
  ipra_eval [shiftBodyG,subst_gradedShift,subst_entry]

private theorem input_next (Z i : PTm n) :
    Γ ⊢[PRAAx] gradeInput Z (succ i) ≐ gradeInput Z i * entry Z i := by
  simpa only [gradeInput,degree_body_at] using SumTactics.prod_succ' (Γ := Γ) degreeBody i Z

private theorem output_next (p W I A Z i : PTm n) :
    Γ ⊢[PRAAx] gradeOutput p W I A Z (succ i) ≐
      gradeOutput p W I A Z i * gradedScalar p W I (entry A i) (entry Z i) := by
  refine (SumTactics.prod_succ' scalarBodyG i _).eqTrans (congrMul (.eqRefl _) ?_)
  ipra_eval [scalarBodyG,subst_gradedScalar,subst_entry]

theorem graded_product (p W D I A Z m : PTm n)
    (h : Γ ⊢[PRAAx] gradedList p W D I A Z m) :
    Γ ⊢[PRAAx] gradeInput Z m ≐ pw p (gradedFactors W I A m) * gradeOutput p W I A Z m := by
  ipra_induct_upto m using [subst_gradeInput,subst_gradedFactors,subst_gradeOutput,pw]
  · unfold gradeInput gradedFactors gradeOutput
    ipra_rw [prod_zero,sum_zero,pw_zero,one_mul,prod_zero]
  · ipra_step [ih,hi] with [h] using [subst_gradedList,subst_gradeInput,subst_gradedFactors,
      subst_gradeOutput,pw]
    have next := (graded_list_at _ _ _ _ _ _ _ _ h hi).andE₂
    ipra_rw [input_next,ih,next,factors_next,pw_add,output_next]
    ipra_ring

theorem graded_product_shift (W D I A m : PTm n) (hI : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] totalDegree A m + (W*D) * gradedFactors W I A m ≐
      (W*I)*m + gradedShifts W D I A m := by
  ipra_induct m using [totalDegree,subst_gradedFactors,subst_gradedShifts]
  · unfold gradedFactors gradedShifts
    ipra_rw [degree_zero,sum_zero,sum_zero]
    ipra_ring
  · ipra_step [ih] with [hI] using [totalDegree,subst_gradedFactors,subst_gradedShifts]
    ipra_scope i sh Δ shifting [W,D,I,A]
    ipra_rw [degree_succ,factors_next,shifts_next,mul_succ]
    refine .eqTrans ?_ ((congrAdd ih (graded_shift W' D' I' (entry A' i) hI)).eqTrans ?_)
    · dsimp only [totalDegree,W',D',I',A',i,sh,Syn.shift]
      ipra_ring
    · dsimp only [W',D',I',A',i,sh,Syn.shift]
      ipra_ring

#print axioms graded_list_at
#print axioms graded_product
#print axioms graded_product_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
