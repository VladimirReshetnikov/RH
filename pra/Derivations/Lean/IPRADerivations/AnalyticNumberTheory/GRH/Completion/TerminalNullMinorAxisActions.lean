import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisCell

/-! Compile the simultaneous substitutions into the matrix list consumed by the network evaluator. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded)
open GaussianRationalProductAlgebra (product_multiply)
open MinorSite (subst_diagram subst_count subst_radix subst_valid subst_value subst_programData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def setup (T D Q : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift Q) ⟶ siteLayout (entry (Syn.shift T) (var 0))
    (MinorSite.diagram (Syn.shift D) (var 0)) (MinorSite.count (Syn.shift D) (var 0)))
ipra_subst setup [Syn.subst_shift,Syn.shift_subst]

theorem setup_at (T D Q s : PTm n) (h : Γ ⊢[PRAAx] setup T D Q)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] siteLayout (entry T s) (MinorSite.diagram D s) (MinorSite.count D s) := by
  ipra_elim h at s with [hs] using [setup,subst_siteLayout,subst_diagram,subst_count,subst_entry]

def actionBody : PTm 2 :=
  action (entry (fstT (var 1)) (var 0)) (MinorSite.count (sndT (var 1)) (var 0))

def actions (T D Q : PTm n) := sequence actionBody Q (pairT T D)
ipra_subst actions

theorem actions_at (T D Q s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (actions T D Q) s ≐ action (entry T s) (MinorSite.count D s) := by
  refine (sequence_decode actionBody hs).eqTrans ?_
  ipra_eval [actionBody,subst_action,subst_count,subst_entry]

theorem network_cell (T D Z Q s : PTm n) (h : Γ ⊢[PRAAx] setup T D Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] direction (entry T s) (MinorSite.radix D s) (entry Z s) (MinorSite.count D s) ≐
      qmul (factor (entry T s) (MinorSite.count D s)) (MinorSite.localValue (actions T D Q) D Z s) := by
  refine (site_action _ _ _ _ _ (setup_at T D Q s h hs) (MinorSite.valid_at D Q s ok hs)).eqTrans ?_
  refine qmul_congr (.eqRefl _) ?_
  unfold MinorSite.localValue
  ipra_congr (MinorSite.value (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(actions_at T D Q s hs).eqSymm,.eqRefl (MinorSite.diagram D s),
      .eqRefl (MinorSite.radix D s),.eqRefl (MinorSite.count D s),.eqRefl (entry Z s)]
    using [MinorSite.subst_value]

#print axioms setup_at
#print axioms actions_at
#print axioms network_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
