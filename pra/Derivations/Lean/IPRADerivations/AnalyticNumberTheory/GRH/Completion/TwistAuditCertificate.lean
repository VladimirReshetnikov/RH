import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistAuditTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistChoiceSelection
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Core.InductTactics
import IPRADerivations.Foundations.BoundedSyntax
import IPRADerivations.Foundations.BoundedReflection

/-!
# Bounded acceptance of the twisted tables on a fixed net

The verifier reads a sequence of chart points and checks every stored Taylor
table against the rational lower bound used by `rows_of_pass`.
Transfer to another query also uses the canonicity and coverage guards.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistAuditCertificate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax
  (BFm formula bit bit_subst bounded_reflection)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (qnormSq squaredTolerance)
open GeneratedExponentTables (count subst_count)
open PrimeRemainderTwistOrdinal (table)
open FarRightSums (ownTable)
open TwistAuditTransfer (pass_at passRow passRows subst_passRow subst_passRows)
open GaussianRationalLowerOrder (lower_mono)
open TwistChoiceSelection (candidateBit candidateCount markedCount chosen subst_candidateBit
  first_passing_of_count_gap)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def pointSyntax (q d J ks w B : PTm n) : BFm n :=
  let s (x : PTm n) := Syn.shift x
  let value := qnormSq (evaluate (ownTable (s q*s d)
    (entry (table (s q) (s d)) (var 0)) (s J) (s ks)) (s w))
  let floor := squaredTolerance (num 4) (s B)
  .all (succ (count q)) (.le (RationalArgmin.left floor value) (RationalArgmin.left value floor))

/-- The literal `passRows` formula at every point in the stored net. -/
def passNet (q d J ks points B : PTm n) : Fm PTm n :=
  let s (x : PTm n) := Syn.shift x
  .all (lt (var 0) (length (s points)) ⟶
    passRows (s q) (s d) (s J) (s ks) (entry (s points) (var 0)) (s B))

ipra_subst passNet [Syn.shift_subst, Syn.subst_shift, subst_length, subst_entry, subst_passRows]

private def netSyntax (q d J ks points B : PTm n) : BFm n :=
  let s (x : PTm n) := Syn.shift x
  .all (length points) (pointSyntax (s q) (s d) (s J) (s ks) (entry (s points) (var 0)) (s B))

private theorem net_formula (q d J ks points B : PTm n) :
    formula (netSyntax q d J ks points B) = passNet q d J ks points B := by
  simp [netSyntax, pointSyntax, formula, BFm.le, passNet, passRows, TwistAuditTransfer.passRow,
    GaussianRationalLowerBounds.lower, RationalArgmin.rationalLE, Syn.shift, le]

private theorem pass_rows_margin_mono (q d J ks w B C : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hBC : Γ ⊢[PRAAx] le B C)
    (rows : Γ ⊢[PRAAx] passRows q d J ks w B) : Γ ⊢[PRAAx] passRows q d J ks w C := by
  unfold passRows
  ipra_enter [ho] with [hB, hBC, rows] using [subst_passRows]
  have old := pass_at (Syn.shift q) (Syn.shift d) (Syn.shift J) (Syn.shift ks)
    (Syn.shift w) (Syn.shift B) (var 0) rows ho
  unfold passRow at old ⊢
  exact lower_mono _ _ _ _ _ hB (le_trans hB hBC) (mul_le_mul_left (num 4) hBC) old

/-- An accepted fixed table net stays accepted at a larger margin denominator. -/
theorem pass_net_margin_mono (q d J ks points B C : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hBC : Γ ⊢[PRAAx] le B C)
    (rows : Γ ⊢[PRAAx] passNet q d J ks points B) : Γ ⊢[PRAAx] passNet q d J ks points C := by
  unfold passNet
  ipra_enter [hi] with [hB, hBC, rows] using [subst_passNet]
  ipra_specialize rows at (var 0) as point with [hi] using [passNet, subst_length, subst_entry, subst_passRows]
  exact pass_rows_margin_mono (Syn.shift q) (Syn.shift d) (Syn.shift J) (Syn.shift ks)
    (entry (Syn.shift points) (var 0)) (Syn.shift B) (Syn.shift C) hB hBC point

/-- The executable test for the entire net. -/
def passBit (q d J ks points B : PTm n) : PTm n := bit (netSyntax q d J ks points B) var

theorem pass_bit (q d J ks points B : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (passBit q d J ks points B ≐ one) (passNet q d J ks points B) := by
  simpa only [passBit, Fm.subst_id, net_formula] using
    bounded_reflection (Γ := Γ) (netSyntax q d J ks points B) var

/-- The checked bit supplies the transfer premise at each stored point. -/
theorem pass_rows_at (q d J ks points B i : PTm n)
    (ok : Γ ⊢[PRAAx] passBit q d J ks points B ≐ one)
    (hi : Γ ⊢[PRAAx] lt i (length points)) :
    Γ ⊢[PRAAx] passRows q d J ks (entry points i) B := by
  have passes := (pass_bit q d J ks points B).iffMp ok
  ipra_elim passes at i with [hi] using [passNet, subst_length, subst_entry, subst_passRows]

/-- The test reads `q` from the selector parameters and the fixed net, stage
and margin from the separate detector data. -/
private def selectorSyntax (J ks points B : PTm 1) : BFm 2 :=
  let x : PTm 2 := var 1
  let data := sndT (sndT x)
  netSyntax (fstT x) (var 0) (inst1 J data) (inst1 ks data) (inst1 points data) (inst1 B data)

/-- The table search uses zero for acceptance, as in `TwistChoiceSelection.chosen`. -/
def failureTest (J ks points B : PTm 1) : PTm 2 :=
  monus one (bit (selectorSyntax J ks points B) var)

theorem failure_test_accepts (J ks points B : PTm 1) (d x : PTm n) :
    let data := sndT (sndT x)
    Γ ⊢[PRAAx] Fm.iff (inst2 (failureTest J ks points B) d x ≐ zero)
      (passNet (fstT x) d (inst1 J data) (inst1 ks data) (inst1 points data) (inst1 B data)) := by
  let code := selectorSyntax J ks points B
  let accepted := bit code ![d,x]
  have check : Γ ⊢[PRAAx] Fm.iff (monus one accepted ≐ zero) (accepted ≐ one) := by
    refine .iffI ?_ ?_
    · ipra_enter [passes]
      have nonzero := LeanProofs.IPRA.Foundations.BoundedReflection.ne_of_compl passes
      ipra_cases (LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases
        (Γ := (monus one accepted ≐ zero) :: Γ) code ![d,x])
        as [rejects, accepts] with [nonzero]
      · exact .botE _ (nonzero.impE rejects)
      · exact accepts
    · ipra_enter [accepts]
      exact (congrMonus (.eqRefl _) accepts).eqTrans (monus_self _)
  have reflect := bounded_reflection (Γ := Γ) code ![d,x]
  simpa only [failureTest, inst2, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, bit_subst,
    Syn.subst_var, code, accepted, selectorSyntax, net_formula, subst_passNet, subst_fstT,
    subst_sndT, subst_inst1, Matrix.cons_val_zero, Matrix.cons_val_one] using check.iffTrans reflect

/-- If every unmarked candidate passes the fixed net, the table search returns
the first candidate whose literal stored tables pass all the comparisons. -/
theorem first_passing_net (detector : PTm 2) (J ks points B : PTm 1) (D x : PTm n)
    (gap : Γ ⊢[PRAAx] lt (markedCount detector D x) (candidateCount D x))
    (bridge : Γ ⊢[PRAAx] .all (le (var 0) (Syn.shift D) ⟶
      (candidateBit (var 0) (Syn.shift x) ≐ one) ⟶
      (inst2 detector (var 0) (Syn.shift x) ≐ zero) ⟶
      (let data := sndT (sndT (Syn.shift x))
       passNet (fstT (Syn.shift x)) (var 0) (inst1 J data) (inst1 ks data)
         (inst1 points data) (inst1 B data)))) :
    let d := chosen (failureTest J ks points B) D x
    let data := sndT (sndT x)
    Γ ⊢[PRAAx] le d D ⋏ (candidateBit d x ≐ one) ⋏
      passNet (fstT x) d (inst1 J data) (inst1 ks data) (inst1 points data) (inst1 B data) := by
  let test := failureTest J ks points B
  have reflected : Γ ⊢[PRAAx] .all (le (var 0) (Syn.shift D) ⟶
      (candidateBit (var 0) (Syn.shift x) ≐ one) ⟶
      (inst2 detector (var 0) (Syn.shift x) ≐ zero) ⟶
      (inst2 test (var 0) (Syn.shift x) ≐ zero)) := by
    ipra_enter [inRange, candidate, unmarked]
    have passes := ((bridge.allOpen.wk3.impE inRange).impE candidate).impE unmarked
    exact (failure_test_accepts J ks points B (var 0) (Syn.shift x)).iffMpr passes
  have accepted := first_passing_of_count_gap detector test D x gap reflected
  exact .andI accepted.andE₁ (.andI accepted.andE₂.andE₁
    ((failure_test_accepts J ks points B (chosen test D x) x).iffMp accepted.andE₂.andE₂))

#print axioms pass_net_margin_mono
#print axioms pass_bit
#print axioms pass_rows_at
#print axioms failure_test_accepts
#print axioms first_passing_net

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistAuditCertificate
