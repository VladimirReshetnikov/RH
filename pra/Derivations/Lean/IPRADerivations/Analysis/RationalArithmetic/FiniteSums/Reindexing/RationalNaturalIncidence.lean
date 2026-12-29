import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalWeightedFubini
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants

/-! # Distributing rational weights over a table of natural multiplicities

Each input i carries a weight and a parameter for a counting program.
Summing the weights by column is equivalent to weighting each input
by its total multiplicity. No positivity is required of the weights. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalIncidence

open_ipra


open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_congr)
open GaussianRationalFubini (row_entry)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalFiniteFubini (row row_sum_at columnFirst)
open RationalFiniteSum (sum)
open RationalKernel (sum_eq)
open RationalWeightedFubini (weighted weighted_row weighted_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def entries (A T : PTm 2) : PTm 3 :=
  natCode (inst2 A (var 1) (inst2 T (var 0) (var 2)))

theorem entries_at (A T : PTm 2) (i j z : PTm n) :
    Γ ⊢[PRAAx] inst3 (entries A T) i j z ≐ natCode (inst2 A j (inst2 T i z)) := by
  simp only [entries,inst3,subst_natCode,subst_inst2,Syn.subst_var,Matrix.cons_val]
  exact .eqRefl _

theorem entries_row (A T : PTm 2) (i M z : PTm n) :
    Γ ⊢[PRAAx] row (entries A T) i M z ≐ natCode (ap2 (sumF A) M (inst2 T i z)) := by
  refine Prf.eqTrans ?_ (RationalSumConstants.sum_nat_codes A M (inst2 T i z))
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_pairT,subst_inst2]
  ipra_scope j _ _ shifting [i,z]
  rw [← GaussianRationalFubini.row_body_at]
  refine (row_entry (entries A T) i' j z').eqTrans ((entries_at A T i' j z').eqTrans ?_)
  simp only [inst2,subst_natCode]
  exact .eqRefl _

def total (A T W : PTm 2) (N M z u : PTm n) :=
  columnFirst (weighted (entries A T) W) N M (pairT z u)

ipra_subst total [RationalFiniteFubini.subst_columnFirst,subst_pairT]

theorem weighted_entry (A T W : PTm 2) (i j z u : PTm n) :
    Γ ⊢[PRAAx] inst3 (weighted (entries A T) W) i j (pairT z u) ≐
      multiply (natCode (inst2 A j (inst2 T i z))) (inst2 W i u) :=
  (weighted_at (entries A T) W i j z u).eqTrans (multiply_congr (entries_at A T i j z) (.eqRefl _))

theorem total_eq (A T W f : PTm 2) (N M z u x : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      multiply (natCode (ap2 (sumF A) (Syn.shift M) (inst2 T (var 0) (Syn.shift z))))
        (inst2 W (var 0) (Syn.shift u)) ≐ inst2 f (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] total A T W N M z u ≐ sum f N x := by
  refine (RationalFiniteFubini.fubini _ _ _ _).eqSymm.eqTrans (sum_eq _ _ _ _ _ ?_)
  ipra_enter [hi] using [subst_pairT]
  ipra_scope i _ _ shifting [M,z,u]
  exact ipra_chain [row_sum_at _ _ _ _, weighted_row (entries A T) W i M' z' u',
    multiply_congr (entries_row A T i M' z') (.eqRefl _),rows.allOpen.wk.impE hi]

#print axioms entries_at
#print axioms entries_row
#print axioms weighted_entry
#print axioms total_eq

end LeanProofs.IPRA.Analysis.RationalIncidence
