import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathAtoms

/-! Each sampled polynomial index gives one row of original factors.
Its pointwise product is the flattened cell product. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (multiply subst_multiply select subst_select select_zero select_one)
open RationalAlgebra (multiply_congr)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)
open Totatives (sg_lt sg_le)
open RationalScalarDeterminantGaussianEmbedding (product subst_product)
open RationalNormalForm (wellFormed subst_wellFormed)
open RationalArithmetic (multiply_guard)
open RationalSumConstants (multiply_one_right)
open RationalAlgebra (multiply_associative multiply_commutative)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_unique)
open GaussianRationalFubini (rowBody row_entry)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def atomRows (Y : PTm 2) : PTm 3 :=
  inst2 atomBody (var 1) (inst2 Y (var 0) (var 2))

theorem atom_rows_at (Y : PTm 2) (d h x : PTm n) :
    inst3 (atomRows Y) d h x = inst2 atomBody h (inst2 Y d x) := by
  simp only [atomRows,inst3,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem atom_block (Y : PTm 2) (d x L : PTm n) :
    Γ ⊢[PRAAx] pathBlock (atomRows Y) x d L ≐ product atomBody L (inst2 Y d x) := by
  ipra_induct_upto L using [subst_pathBlock,subst_product,subst_inst2]
  · exact (product_zero _ _).eqTrans (product_zero _ _).eqSymm
  · ipra_step [ih,_hj] using [subst_pathBlock,subst_product,subst_inst2]
    refine (path_block_next _ _ _ _).eqTrans
      ((multiply_congr ih ?_).eqTrans (product_succ _ _ _).eqSymm)
    rw [atom_rows_at]
    exact .eqRefl _

def atomInputs (p : PTm 1) (W : PTm 2) (N : PTm 1) (A : PTm 2) (J : PTm 1)
    (B : PTm 2) (m R k i t : PTm 1) :=
  atomData (Syn.shift p) W (Syn.shift N) A (Syn.shift J) B (Syn.shift m)
    (Syn.shift R) (Syn.shift k) (Syn.shift i) (Syn.shift t)

theorem atom_inputs_at (p : PTm 1) (W : PTm 2) (N : PTm 1) (A : PTm 2) (J : PTm 1)
    (B : PTm 2) (m R k i t d : PTm 1) :
    inst2 (atomInputs p W N A J B m R k i t) d (var 0) =
      atomData p (inst2 W d (var 0)) N (inst2 A d (var 0)) J (inst2 B d (var 0)) m R k i t := by
  simp only [atomInputs,inst2,subst_atomData,sample_read_shift]

#print axioms atom_rows_at
#print axioms atom_block
#print axioms atom_inputs_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
