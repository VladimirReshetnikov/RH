import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPairRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainHomogeneous

/-! Read a coded row of rational Schur coefficients after a matrix action.
The parameter of the integer lift may differ from the matrix parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr)
open RationalIntegerNormalization (normalize)
open RationalFiniteFubini (subst_row subst_column)
open TerminalJetChain (column_pair pairing pushes pullback_at adjoint_scale covariant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def atPoint (L : PTm 2) (y : PTm 1) : PTm 2 := inst2 L (var 0) (inst1 y (var 1))

theorem at_point_value (L : PTm 2) (y : PTm 1) (i x : PTm n) :
    inst2 (atPoint L y) i x = inst2 L i (inst1 y x) := by
  unfold atPoint
  rw [inst2,subst_inst2,subst_inst1,Syn.subst_var,Syn.subst_var]
  rfl

def rowAction (R : PTm 2) (K : PTm 3) (W P J x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift W) ⟶ entry (Syn.shift P) (var 0) ≐
    RationalFiniteFubini.row (TerminalJetChain.second R K) (var 0) (Syn.shift J) (Syn.shift x))

theorem read_row_action (L R : PTm 2) (K : PTm 3) (W P J x : PTm n)
    (h : Γ ⊢[PRAAx] rowAction R K W P J x) :
    Γ ⊢[PRAAx] pairRow L W P x ≐ RationalFiniteFubini.rowFirst (TerminalJetChain.tensor L R K) W J x := by
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT]
  refine (pair_body_at _ _ _ _).eqTrans ?_
  exact (multiply_congr (.eqRefl _) (h.allOpen.wk.impE hi)).eqTrans
    ((TerminalJetChain.row_value L R K _ _ _).eqSymm.eqTrans (RationalFiniteFubini.row_sum_at _ _ _ _).eqSymm)

#print axioms at_point_value
#print axioms read_row_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
