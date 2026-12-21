import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity
import IPRADerivations.Foundations.GuardedTotalization
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrderPairing

/-! # Signed powers of X modulo Xʰ + 1 -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic

open_ipra
open RationalMatrixDistributivity (matNeg_neg)

open LeanProofs.IPRA.Foundations.BoundedFormulas (not_of_one not_of_zero)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open RationalBlockTriangular (matNeg subst_matNeg matNeg_congr_matEq)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h j : PTm n}

def signed (b v h : PTm n) := sel b (matNeg v h one) v

def power (h j : PTm n) :=
  signed (par (quo j h)) (stdCol h (rem j h)) h

ipra_subst signed [sel,subst_matNeg]
ipra_subst power [subst_signed,subst_ap1,subst_ap2,subst_stdCol]

theorem below (hj : Γ ⊢[PRAAx] lt j h) : Γ ⊢[PRAAx] power h j ≐ stdCol h j := by
  have qr := Division.div_mod_of_lt (Common.pos_of_one_le (by ipra_le! with [hj])) hj
  unfold power
  ipra_rw [qr.andE₁,qr.andE₂] using [subst_signed,subst_ap1,subst_stdCol]
  exact sel_zero par_zero

theorem flip (q v h : PTm n) :
    Γ ⊢[PRAAx] matEq (signed (par (succ q)) v h) (matNeg (signed (par q) v h) h one) h one := by
  ipra_rw [par_succ q] using [subst_matEq,subst_signed]
  ipra_rcases par_cases q as e | e
  · exact matEq_trans (matEq_of_eq (sel_one (not_of_zero e)))
      (matNeg_congr_matEq (matEq_of_eq (sel_zero e).eqSymm))
  · exact matEq_trans (matEq_of_eq (sel_zero (not_of_one e)))
      (matEq_trans (matEq_symm (matNeg_neg v h one))
        (matNeg_congr_matEq (matEq_of_eq (sel_one e).eqSymm)))

theorem wrap (j : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] matEq (power h (j+h)) (matNeg (power h j) h one) h one := by
  have div := Division.div_mod_add_mul (x := j) (k := one) (Common.pos_of_one_le hh)
  have eq : Γ ⊢[PRAAx] j + h * one ≐ j+h := by ipra_ring
  have q := (congrAp2 quoF eq.eqSymm (.eqRefl h)).eqTrans
    (div.andE₁.eqTrans (succ_eq_add_one _).eqSymm)
  have r := (congrAp2 remF eq.eqSymm (.eqRefl h)).eqTrans div.andE₂
  unfold power
  ipra_rw [q,r] using [subst_matEq,subst_signed,subst_ap1,subst_stdCol,subst_matNeg]
  exact flip _ _ _

#print axioms below
#print axioms flip
#print axioms wrap

end LeanProofs.IPRA.Analysis.RationalNegacyclic
