import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingPairFubini
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceContraction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSumNatural

/-! Read each column after the exchange of sums as a single rational multiple of a natural contraction. -/

set_option autoImplicit false
set_option maxHeartbeats 1120000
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
open LiftDual (pairedMatrix paired_matrix_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem paired_column_entry (d U i : PTm 1) (R B : PTm 3) (c : PTm 2) (j t x l : PTm n) :
    let T := pairedMatrix d U i (sourceMatrix R c) B
    let V := contractionMatrix d U i R B
    Γ ⊢[PRAAx] inst3 T j t (pairT x l) ≐
      multiply (inst2 c t x) (natCode (inst3 V j t (pairT x l))) := by
  intro T V
  refine (paired_matrix_at d U i (sourceMatrix R c) B j t x l).eqTrans ?_
  rw [source_matrix_at]
  refine (multiply_associative _ _ _).eqTrans (multiply_congr (.eqRefl _) ?_)
  exact (natCode_multiply _ _).eqTrans (natCode_congr (contraction_at _ _ _ _ _ _ _ _ _).eqSymm)

theorem paired_column (d U i : PTm 1) (R B : PTm 3) (c : PTm 2) (J t x l : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteFubini.column (pairedMatrix d U i (sourceMatrix R c) B)
      t J (pairT x l) ≐ multiply (inst2 c t x) (natCode (contraction d U i R B J t x l)) := by
  refine sum_scaled_natural _ _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_inst2,subst_pairT]
  rw [← GaussianRationalFubini.column_body_at,← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ((paired_column_entry d U i R B c _ _ _ _).eqTrans ?_)
  exact multiply_congr (.eqRefl _) (natCode_congr (column_entry _ _ _ _).eqSymm)

#print axioms paired_column_entry
#print axioms paired_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
