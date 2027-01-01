import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianIntegerCells
import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianPaddedCoefficientNorm
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianIntegerNorm

/-! # Natural row mass of an integral coefficient table

A row containing one coefficient per exponent, then zeros, has
natural mass equal to the polynomial's rational coefficient norm. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.GaussianIntegerCells

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientL1 (normBody norm_body_at prefixNorm coefficientNorm exponentBuffer_norm)
open GaussianIntegerCell (mag subst_mag qL1_eq_natCode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open RationalFiniteSum (subst_term)
open RationalSignedInteger (natCode subst_natCode natCode_congr natural_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B r i m P H e : PTm n}

def rowMassBody : PTm 2 := mag (cell (fstT (var 1)) (sndT (var 1)) (var 0))

def rowMass (B i m : PTm n) := ap2 (sumF rowMassBody) m (pairT B i)

ipra_subst rowMass [subst_ap2,subst_pairT]

theorem rowMassBody_at (B i e : PTm n) :
    Γ ⊢[PRAAx] inst2 rowMassBody e (pairT B i) ≐ mag (cell B i e) := by
  ipra_eval [rowMassBody,subst_mag,subst_cell]

theorem rowMass_prefixNorm (hint : Γ ⊢[PRAAx] integerRect B r m) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] natCode (rowMass B i m) ≐ prefixNorm (entry B i) m := by
  refine (natural_sum normBody rowMassBody m (entry B i) (pairT B i) ?_).eqSymm
  ipra_enter [he] with [hint,hi] using [subst_integerRect,subst_term,subst_entry,subst_natCode,
    subst_pairT,subst_inst2]
  rw [norm_body_at]
  exact (qL1_eq_natCode (integerRect_at hint hi he)).eqTrans (natCode_congr (rowMassBody_at _ _ _).eqSymm)

def coefficientRow (B i m P H : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  cell (Syn.shift B) (Syn.shift i) (var 0) ≐ exponentCoefficient (Syn.shift P) (Syn.shift H) (var 0))

ipra_subst coefficientRow [subst_cell,subst_exponentCoefficient]

theorem coefficientRow_at (h : Γ ⊢[PRAAx] coefficientRow B i m P H) (he : Γ ⊢[PRAAx] lt e m) :
    Γ ⊢[PRAAx] cell B i e ≐ exponentCoefficient P H e := by
  ipra_elim h at e with [he] using [coefficientRow,subst_cell,subst_exponentCoefficient]

theorem rowMass_coefficientNorm (hint : Γ ⊢[PRAAx] integerRect B r m)
    (hi : Γ ⊢[PRAAx] lt i r) (hread : Γ ⊢[PRAAx] coefficientRow B i m P H)
    (hlen : Γ ⊢[PRAAx] length P ≐ succ H) (hm : Γ ⊢[PRAAx] le (succ H) m) :
    Γ ⊢[PRAAx] natCode (rowMass B i m) ≐ coefficientNorm P := by
  refine (rowMass_prefixNorm hint hi).eqTrans (exponentBuffer_norm ?_ hlen hm)
  unfold GaussianCoefficientL1.exponentBuffer
  ipra_enter [he] with [hread] using [subst_coefficientRow,subst_entry,subst_exponentCoefficient]
  exact coefficientRow_at hread he

#print axioms subst_rowMass
#print axioms rowMassBody_at
#print axioms rowMass_prefixNorm
#print axioms subst_coefficientRow
#print axioms coefficientRow_at
#print axioms rowMass_coefficientNorm

end LeanProofs.IPRA.Analysis.GaussianIntegerCells
