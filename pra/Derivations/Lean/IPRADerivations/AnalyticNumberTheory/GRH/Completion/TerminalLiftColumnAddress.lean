import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftLabelIndices

/-! # Reading the selected source column

The outer address stores the output column number. A selection
program recovers the corresponding source column, allowing repeated
use of the same column across different translations. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family

open_ipra
open LeanProofs.IPRA.Foundations.FamilyComposition (atPoint at_point_eq)
open TerminalLiftScaledRows (input)
open TerminalTraceGram (Data)

def selectedColumn : PTm 2 :=
  let payload := sndT (sndT (var 1))
  let extra := sndT (sndT (sndT payload))
  fstT (sndT (fstT extra))

def columnReader (f : PTm 2) : PTm 2 :=
  inst2 (labelReader f) selectedColumn (var 1)

variable {n : ℕ} {Γ : List (Fm PTm n)} (d : Data n) (A T t a W J D y i j h U v l : PTm n)

theorem label_read (R : PTm 2) :
    Γ ⊢[PRAAx] inst2 (labelReader R) l (observationInput t a W J D y i j h U (info d A T v))
      ≐ inst2 R l v :=
  (tuple_read t a W J D y i j h U (info d A T v) (atPoint R infoParameter) l).eqTrans
    (at_point_eq R infoParameter l (info_parameter d A T v))

theorem selected_column :
    Γ ⊢[PRAAx] inst2 selectedColumn l (observationInput t a W J D y i j h U v) ≐ j := by
  simp only [inst2,selectedColumn,subst_sndT,subst_fstT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    observationInput,packed,input,extraData,address]
  ipra_pair_simp

theorem column_read (f : PTm 2) :
    Γ ⊢[PRAAx] inst2 (columnReader f) l (observationInput t a W J D y i j h U (info d A T v))
      ≐ inst2 f j v := by
  refine .eqTrans ?_ (label_read d A T t a W J D y i j h U v j f)
  unfold columnReader
  rw [inst2,subst_inst2,Syn.subst_var]
  exact congrInst2 _ (selected_column t a W J D y i j h U (info d A T v) l) (.eqRefl _)

#print axioms label_read
#print axioms selected_column
#print axioms column_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family
