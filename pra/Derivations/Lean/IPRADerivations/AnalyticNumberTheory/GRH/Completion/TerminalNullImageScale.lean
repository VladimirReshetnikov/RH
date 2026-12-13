import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullImageColumn

/-! Move the common multiplier from the output column to each retained weight. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalJetChain (first first_at sum_eq)
open GaussianRationalFubini (columnBody column_entry)
open RationalFiniteFubini (column)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalSumLinearity (sum_homogeneous scaled_term)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaled (L : PTm 2) (c : PTm 1) : PTm 2 := multiply (inst1 c (var 1)) L

theorem scaled_at (L : PTm 2) (c : PTm 1) (i y : PTm n) :
    inst2 (scaled L c) i y = multiply (inst1 c y) (inst2 L i y) := by
  simp only [scaled,inst2,subst_multiply,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem scale_column (L : PTm 2) (B : PTm 3) (c : PTm 1) (j N y : PTm n) :
    Γ ⊢[PRAAx] column (first (scaled L c) B) j N y ≐
      multiply (inst1 c y) (column (first L B) j N y) := by
  refine Prf.eqTrans ?_ (sum_homogeneous _ _ _ _)
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT,subst_inst1]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ?_
  rw [first_at,scaled_at]
  refine (multiply_associative _ _ _).eqTrans (Prf.eqTrans ?_ (scaled_term _ _ _ _).eqSymm)
  refine multiply_congr (.eqRefl _) (Prf.eqTrans ?_ (column_entry _ _ _ _).eqSymm)
  rw [first_at]
  exact .eqRefl _

#print axioms scaled_at
#print axioms scale_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout
