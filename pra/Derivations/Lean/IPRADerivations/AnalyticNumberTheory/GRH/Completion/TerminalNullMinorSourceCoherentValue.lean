import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceCoherence

/-! At every site replace only the right matrices on the local list of
addresses. Their products therefore use one global assignment. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorSite (radix subst_radix)
open MinorAxis (directions subst_directions directionBody direction_at data subst_data)
open GaussianRationalFiniteProduct (qprod subst_qprod product_zero product_succ)
open GaussianRationalSyntheticDivision (qmul_congr)
open MinorAxis (setup subst_setup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coherent_piece (T D Z Q Y G C m N b z s : PTm n)
    (a : Γ ⊢[PRAAx] setup T D Q) (h : Γ ⊢[PRAAx] coherent T D Z Q Y G C m N)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] inst2 MinorAxis.directionBody s (MinorAxis.data (sample T Q b z) D Z) ≐
      piece T D (global b z Y G C m Q N) N s := by
  have c := coherent_at _ _ _ _ _ _ _ _ _ _ h hs
  refine (direction_at _ _ _ _).eqTrans ?_
  refine (common_direction _ _ _ _ _ _ _ _ _ _ _ _ _
    (sample_source T Q b z s hs) (sample_tail T Q b z s hs) c.andE₁).eqTrans ?_
  exact slots_change _ _ _ _ _ _ _ _ _ _ _ (coherent_local _ _ _ _ _ _ _ _ _ _ a h hs) c.andE₂

theorem coherent_product (T D Z Q Y G C m N b z k : PTm n)
    (a : Γ ⊢[PRAAx] setup T D Q) (h : Γ ⊢[PRAAx] coherent T D Z Q Y G C m N) (hk : Γ ⊢[PRAAx] le k Q) :
    Γ ⊢[PRAAx] qprod MinorAxis.directionBody k (MinorAxis.data (sample T Q b z) D Z) ≐
      through T D (global b z Y G C m Q N) N k := by
  ipra_induct_upto k using [subst_qprod,MinorAxis.subst_data,subst_sample,subst_through,subst_global]
  · exact (product_zero _ _).eqTrans (through_zero _ _ _ _).eqSymm
  · ipra_step [ih,hs] with [a,h,hk] using [subst_qprod,MinorAxis.subst_data,subst_sample,
      subst_through,subst_global,subst_coherent,subst_setup]
    refine (product_succ _ _ _).eqTrans (Prf.eqTrans ?_ (through_succ _ _ _ _ _).eqSymm)
    exact qmul_congr ih (coherent_piece _ _ _ _ _ _ _ _ _ _ _ _ a h (lt_of_lt_of_le hs hk))

#print axioms coherent_piece
#print axioms coherent_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
