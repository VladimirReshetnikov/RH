import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingPairApproximation

/-! Separate each rational scalar from the natural contraction of the corresponding source coefficients with a projected column. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LiftDual (projected subst_projected)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_multiply natCode_congr)
open GaussianRationalFubini (columnBody column_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourceMatrix (R : PTm 3) (c : PTm 2) : PTm 3 :=
  multiply (inst2 c (var 1) (var 2)) (natCode R)

def contractionMatrix (d U i : PTm 1) (R B : PTm 3) : PTm 3 :=
  let x := fstT (var 2)
  let l := sndT (var 2)
  let z := entry (inst3 B (var 0) (inst1 i x) x) l
  inst3 R (var 0) (var 1) x * projected (inst1 d x) (inst1 U x) (var 0) z

def contraction (d U i : PTm 1) (R B : PTm 3) (J t x l : PTm n) :=
  ap2 (sumF (GaussianRationalFubini.columnBody (contractionMatrix d U i R B))) J (pairT t (pairT x l))
ipra_subst contraction

theorem source_matrix_at (R : PTm 3) (c : PTm 2) (j t x : PTm n) :
    inst3 (sourceMatrix R c) j t x = multiply (inst2 c t x) (natCode (inst3 R j t x)) := by
  simp only [inst3,sourceMatrix,subst_multiply,subst_inst2,subst_natCode,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem contraction_at (d U i : PTm 1) (R B : PTm 3) (j t x l : PTm n) :
    Γ ⊢[PRAAx] inst3 (contractionMatrix d U i R B) j t (pairT x l) ≐
      inst3 R j t x * projected (inst1 d x) (inst1 U x) j (entry (inst3 B j (inst1 i x) x) l) := by
  ipra_eval [contractionMatrix,subst_inst3,subst_inst1,subst_entry,subst_projected]
  have e := fst_pair (Γ := Γ) x l
  refine congrMul (congrInst3 R (.eqRefl _) (.eqRefl _) e) ?_
  refine congrMul (.eqRefl _) (LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr ?_ (.eqRefl _))
  refine congrInst3 B (.eqRefl _) ?_ e
  ipra_congr (inst1 i (var 0) : PTm 1) with [e] using [subst_inst1]

#print axioms source_matrix_at
#print axioms contraction_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
