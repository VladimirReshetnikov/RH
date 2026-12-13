import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceShared
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceAssembly

/-! One common substitution gives an equality of whole direction products
by induction over the original sequence of sites. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shared (T D Z Q Y G C m N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift Q) ⟶ sharedAt (entry (Syn.shift T) (var 0))
    (radix (Syn.shift D) (var 0)) (entry (Syn.shift Z) (var 0)) (Syn.shift Y) (Syn.shift G)
    (Syn.shift C) (Syn.shift m) (Syn.shift Q) (Syn.shift N))
ipra_subst shared [Syn.subst_shift,Syn.shift_subst]

theorem shared_at (T D Z Q Y G C m N s : PTm n) (h : Γ ⊢[PRAAx] shared T D Z Q Y G C m N)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] sharedAt (entry T s) (radix D s) (entry Z s) Y G C m Q N := by
  ipra_elim h at s with [hs] using [shared,subst_sharedAt,subst_entry,subst_radix]

theorem shared_piece (T D Z Q Y G C m N b z s : PTm n)
    (h : Γ ⊢[PRAAx] shared T D Z Q Y G C m N) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] inst2 MinorAxis.directionBody s (MinorAxis.data (sample T Q b z) D Z) ≐
      piece T D (global b z Y G C m Q N) N s :=
  (direction_at _ _ _ _).eqTrans (common_direction _ _ _ _ _ _ _ _ _ _ _ _ _
    (sample_source T Q b z s hs) (sample_tail T Q b z s hs)
    (shared_at T D Z Q Y G C m N s h hs))

theorem shared_product (T D Z Q Y G C m N b z k : PTm n)
    (h : Γ ⊢[PRAAx] shared T D Z Q Y G C m N) (hk : Γ ⊢[PRAAx] le k Q) :
    Γ ⊢[PRAAx] qprod MinorAxis.directionBody k (MinorAxis.data (sample T Q b z) D Z) ≐
      through T D (global b z Y G C m Q N) N k := by
  ipra_induct_upto k using [subst_qprod,MinorAxis.subst_data,subst_sample,subst_through,subst_global]
  · exact (product_zero _ _).eqTrans (through_zero _ _ _ _).eqSymm
  · ipra_step [ih,hs] with [h,hk] using [subst_qprod,MinorAxis.subst_data,subst_sample,
      subst_through,subst_global,subst_shared]
    refine (product_succ _ _ _).eqTrans (Prf.eqTrans ?_ (through_succ _ _ _ _ _).eqSymm)
    exact qmul_congr ih (shared_piece _ _ _ _ _ _ _ _ _ _ _ _ h (lt_of_lt_of_le hs hk))

#print axioms shared_at
#print axioms shared_piece
#print axioms shared_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
