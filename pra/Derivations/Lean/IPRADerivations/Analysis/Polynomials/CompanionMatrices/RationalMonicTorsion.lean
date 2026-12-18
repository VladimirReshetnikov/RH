import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicNoFixedPoint

/-! # Detecting torsion by the coefficient list

Comparing embedded coefficients allows unreduced rational codes.
In a monic domain a nonidentity element of finite order gives an
integral cyclic action whenever the modulus and the element have
integral coefficients at the prime in question.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalMonicCyclicAction

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianPolynomialMonicRemainderSpecialization (sequences_equal_of_entries)
open GaussianPolynomialMultiplicationMatrix (slot slot_range)
open RationalCyclicAction (difference power matEq_of_lift)
open RationalGaussianEmbedding (embed embed_eq_iff scalarOne subst_scalarOne)
open RationalMatrixAlgebra
open RationalMonicConstant (constant subst_constant)
open RationalMonicDomain (domain)
open RationalMonicIteration (iterate shape subst_iterate)
open RationalMonicReadback (first_cell)
open RationalMonicRepresentation (represented)
open RationalMonicScalarNorm (multiplicationMatrix subst_multiplicationMatrix)
open RationalMonicScalarRemainderSpecialization (scalarRows subst_scalarRows)
open RationalPrimeValuation (nonzero)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarRows (row_value)
open RationalSquareComposition (trans symm get)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G H m i : PTm n}

theorem read_first (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] embed (cell (multiplicationMatrix F G m) (slot m i) zero) ≐
      entry (scalarRows G m) i := by
  have s := slot_range m i hi
  exact (matrix_lookup (multiplicationMatrix F G m) m m _ _ s hm).eqSymm.eqTrans
    ((get (represented F G m hm hf hg) s hm).eqTrans
      ((first_cell F G m i hi).eqTrans (row_value G m i hi).eqSymm))

theorem faithful (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (hh : Γ ⊢[PRAAx] rowShape H m zero)
    (h : Γ ⊢[PRAAx] matEq (multiplicationMatrix F G m) (multiplicationMatrix F H m) m m) :
    Γ ⊢[PRAAx] scalarRows G m ≐ scalarRows H m := by
  apply sequences_equal_of_entries
  ipra_enter [hi] with [hm,hf,hg,hh,h] using
    [subst_scalarRows,subst_rowShape,subst_matEq,subst_multiplicationMatrix]
  have e := (embed_eq_iff _ _).iffMpr (matEq_at h (slot_range _ _ hi) hm)
  exact (read_first hm hf hg hi).eqSymm.eqTrans (e.eqTrans (read_first hm hf hh hi))

theorem action_of_equal (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (hh : Γ ⊢[PRAAx] rowShape H m zero)
    (h : Γ ⊢[PRAAx] scalarRows G m ≐ scalarRows H m) :
    Γ ⊢[PRAAx] matEq (multiplicationMatrix F G m) (multiplicationMatrix F H m) m m := by
  have e := RationalMonicAction.actions F m G H hm h
  exact matEq_of_lift (A := multiplicationMatrix F G m) (B := multiplicationMatrix F H m)
    (m := m) (trans (represented F G m hm hf hg) (trans e (symm (represented F H m hm hf hh))))

def isOne (G m : PTm n) := scalarRows G m ≐ scalarRows (constant scalarOne m) m
ipra_subst isOne [subst_scalarRows,subst_constant,subst_scalarOne]

theorem nontrivial_of_entry (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] neg (embed (cell G i zero) ≐ embed (cell (constant scalarOne m) i zero))) :
    Γ ⊢[PRAAx] neg (isOne G m) := by
  refine .impI (h.wk.impE ?_)
  have a : isOne G m :: Γ ⊢[PRAAx] scalarRows G m ≐ scalarRows (constant scalarOne m) m := Prf.hyp0
  have e := entry_congr a (.eqRefl i)
  exact (row_value G m i hi.wk).eqSymm.eqTrans
    (e.eqTrans (row_value (constant scalarOne m) m i hi.wk))

theorem period_of_residue (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (h : Γ ⊢[PRAAx] isOne (iterate F G m scalarOne i) m) :
    Γ ⊢[PRAAx] matEq (power (multiplicationMatrix F G m) m i) (identityMat m) m m := by
  have act := action_of_equal hm hf (shape F G m scalarOne i)
    (RationalMonicConstant.shape scalarOne m) h
  exact matEq_trans (matEq_symm (power_action i hm len hf hg))
    (matEq_trans act (unit_action hm len hf))

theorem free_of_residue (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (field : Γ ⊢[PRAAx] domain F m) (h : Γ ⊢[PRAAx] neg (isOne G m)) :
    Γ ⊢[PRAAx] nonzero (determinant (difference (multiplicationMatrix F G m) m) m) := by
  apply difference_nonzero hm len hf hg field
  refine .impI (h.wk.impE ?_)
  exact faithful hm.wk hf.wk hg.wk (RationalMonicConstant.shape scalarOne m)
    (matEq_trans Prf.hyp0 (matEq_symm (unit_action hm len hf).wk))

#print axioms faithful
#print axioms action_of_equal
#print axioms nontrivial_of_entry
#print axioms period_of_residue
#print axioms free_of_residue

end LeanProofs.IPRA.Analysis.RationalMonicCyclicAction
