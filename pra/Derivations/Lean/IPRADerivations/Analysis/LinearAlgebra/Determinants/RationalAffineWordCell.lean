import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.SignedRowVariation
import IPRADerivations.Analysis.Polynomials.Determinants.GaussianPolynomialDeterminant
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalCode
import IPRADerivations.Core.Descent

/-! # Signed matrix entries in permutation-word order

The coefficient of factor k is the numerator in column k at the row
specified by digit k. The paired parameter carries the word index and
the common input of the matrix and dimension programs. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAffineDeterminant

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminant (wordCode subst_wordCode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalSupMetric (numeratorOf subst_numeratorOf)

def coeff (P d : PTm 1) : ZT 2 :=
  let y := sndT (var 1)
  let m := inst1 d y
  let w := wordCode m (fstT (var 1))
  numeratorOf (cell (inst1 P y) (digit m w (var 0)) (var 0))

theorem coeff_at {n : ℕ} {Γ : List (Fm PTm n)} (P d : PTm 1) (k r y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (RowVariation.entry (coeff P d) k (pairT r y))
      (numeratorOf (cell (inst1 P y) (digit (inst1 d y) (wordCode (inst1 d y) r) k) k)) := by
  change Γ ⊢[PRAAx] ZT.eq ((coeff P d).subst ![k,pairT r y]) _
  simp only [coeff,subst_numeratorOf,subst_cell,subst_digit,subst_wordCode,subst_inst1,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair r y,snd_pair r y]
    using [subst_numeratorOf,subst_cell,subst_digit,subst_wordCode,subst_inst1]
  exact .eqRefl _

#print axioms coeff_at

end LeanProofs.IPRA.Analysis.RationalAffineDeterminant
