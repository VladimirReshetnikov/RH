import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightClassSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonzeroSummand

/-! # Recover an input of a nonzero collected weight

The search returns an original row with a nonzero weight, a failed
test and the chosen destination. No positivity assumption is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.WeightRepresentatives

open_ipra
open GaussianRationalFubini (row_entry)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (select_one)
open RationalDivision (rationalEq_of_eq)
open RationalFiberSum (sendTo send_at send_miss)
open RationalFiniteSum (witness witness_nonzero subst_witness)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra (condVal_one condVal_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B key count W : PTm 2} {N k i z l : PTm n}

def contributor (A B key count W : PTm 2) (N k i z : PTm n) :=
  let V := sendTo (representative A B key count) (omitWeights A B W)
  witness (GaussianRationalFubini.rowBody V) N (pairT k (pairT i z))

ipra_subst contributor [subst_witness]

def contributes (A B key count W : PTm 2) (N k i z l : PTm n) :=
  lt l N ⋏ (inst2 (representative A B key count) l (pairT i z) ≐ k) ⋏
    neg (inst2 A l z ≐ inst2 B l z) ⋏ neg (rationalEq (weightAt W l i z) scalarZero)

ipra_subst contributes [neg,subst_inst2,subst_rationalEq,subst_weightAt,subst_scalarZero]

theorem entry_contributes (hl : Γ ⊢[PRAAx] lt l N)
    (nz : Γ ⊢[PRAAx] neg (rationalEq (entry A B key count W k l i z) scalarZero)) :
    Γ ⊢[PRAAx] contributes A B key count W N k i z l := by
  let tag := representative A B key count
  let V := omitWeights A B W
  have e := row_entry (Γ := Γ) (sendTo tag V) k l (pairT i z)
  have dest : Γ ⊢[PRAAx] inst2 tag l (pairT i z) ≐ k := by
    ipra_rcases eq_or_ne (inst2 tag l (pairT i z)) k as yes | no with [nz,e]
    · exact yes
    exact .botE _ (nz.impE (rationalEq_of_eq (e.eqTrans (send_miss V (Order.ne_symm no)))))
  rw [send_at] at e
  have w := (e.eqTrans (select_one _ _ _ (eqb_of_eq dest))).eqTrans (omitted_weight A B W l i z)
  have miss : Γ ⊢[PRAAx] neg (inst2 A l z ≐ inst2 B l z) :=
    .impI (nz.wk.impE (rationalEq_of_eq (w.wk.eqTrans (condVal_one (eqb_of_eq Prf.hyp0)))))
  have raw := w.eqTrans (condVal_zero (eqb_of_ne miss))
  refine .andI hl (.andI dest (.andI miss ?_))
  unfold entry at nz
  ipra_rw [raw] at nz using [neg,subst_rationalEq]
  exact nz

theorem contributor_spec (size : Γ ⊢[PRAAx] inst2 count i z ≐ N)
    (nz : Γ ⊢[PRAAx] neg (rationalEq (weightAt (collected A B key count W) k i z) scalarZero)) :
    Γ ⊢[PRAAx] contributes A B key count W N k i z (contributor A B key count W N k i z) := by
  have e := (route_at (representative A B key count) (omitWeights A B W) k size).eqTrans
    (RationalFiberSum.grouped_at _ _ _ _ _)
  unfold collected at nz
  ipra_rw [e] at nz using [neg,subst_rationalEq]
  unfold RationalFiniteFubini.row at nz
  have row := witness_nonzero nz
  exact entry_contributes row.andE₁ row.andE₂

#print axioms entry_contributes
#print axioms contributor_spec

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.WeightRepresentatives
