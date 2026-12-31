import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftFamily
import IPRADerivations.Foundations.TupleParameter

/-! # Reading the class list inside an observation

A family carries an unrestricted parameter in its last slot. Use it
for the generator naming the stabilized lists. The two outer indices,
packet data, diagram and price scales do not change the chosen tuple. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family

open_ipra
open LeanProofs.IPRA.Foundations.FamilyComposition (atPoint at_point_eq count_at_point
  edge_at_point small_at_point)
open TerminalLiftScaledRows (input)
open TerminalLiftTuple (count edge small)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tupleParameter : PTm 1 :=
  let payload := sndT (sndT (var 0))
  let extra := sndT (sndT (sndT payload))
  sndT (sndT extra)

def tupleReader (r : PTm 2) := atPoint r tupleParameter

def observationInput (t a W J D y l j h U v : PTm n) :=
  pairT (pairT t a) (pairT J (packed W J D y (extraData l j h U v)))

ipra_subst observationInput

variable (t a W J D y l j h U v : PTm n)

theorem tuple_parameter :
    Γ ⊢[PRAAx] inst1 tupleParameter (observationInput t a W J D y l j h U v) ≐ v := by
  simp only [inst1,tupleParameter,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,
    observationInput,packed,input,extraData]
  ipra_pair_simp

theorem tuple_read (r : PTm 2) (i : PTm n) :
    Γ ⊢[PRAAx] inst2 (tupleReader r) i (observationInput t a W J D y l j h U v) ≐ inst2 r i v :=
  at_point_eq _ _ _ (tuple_parameter _ _ _ _ _ _ _ _ _ _ _)

theorem tuple_count (r : PTm 2) (k : PTm n) :
    Γ ⊢[PRAAx] count (tupleReader r) (observationInput t a W J D y l j h U v) k ≐ count r v k :=
  count_at_point _ _ _ (tuple_parameter _ _ _ _ _ _ _ _ _ _ _)

theorem tuple_edge (r : PTm 2) (p i : PTm n) :
    Γ ⊢[PRAAx] edge (tupleReader r) (observationInput t a W J D y l j h U v) p i ≐ edge r v p i :=
  edge_at_point _ _ _ _ (tuple_parameter _ _ _ _ _ _ _ _ _ _ _)

theorem tuple_small {r : PTm 2} {k S : PTm n} (hr : Γ ⊢[PRAAx] small r v k S) :
    Γ ⊢[PRAAx] small (tupleReader r) (observationInput t a W J D y l j h U v) k S :=
  small_at_point _ _ (tuple_parameter _ _ _ _ _ _ _ _ _ _ _) hr

#print axioms subst_observationInput
#print axioms tuple_parameter
#print axioms tuple_read
#print axioms tuple_count
#print axioms tuple_edge
#print axioms tuple_small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family
