import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalAffineWordCell
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalScalarDeterminantGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Core.InductionSubstitution

/-! # The orientation of a determinant word

The inversion parity bit gives the signed coefficient 1 − 2p. The
rational sign of the same word represents this integer at denominator one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAffineDeterminant

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (parity parity_cases subst_parity)
open GaussianPolynomialDeterminant (wordCode subst_wordCode)
open RationalArithmetic (represents)
open RationalRepresentations (represents_negative scalar_congr)
open RationalScalarDeterminantGaussianEmbedding (sign sign_even sign_odd)

def orientation (d : PTm 1) : ZT 2 :=
  let m := inst1 d (var 1)
  ZT.ofNat one - ZT.ofNat (two * parity m (wordCode m (var 0)))

theorem orientation_at {n : ℕ} {Γ : List (Fm PTm n)} (d : PTm 1) (r y : PTm n) :
    Γ ⊢[PRAAx] represents (sign (inst1 d y) (wordCode (inst1 d y) r))
      (RowVariation.entry (orientation d) r y) one := by
  change Γ ⊢[PRAAx] represents _ ((orientation d).subst ![r,y]) one
  simp only [orientation,ZT.subst_sub,ZT.subst_ofNat,PTm.subst_mul,InductTactics.subst_one,
    InductTactics.subst_two,subst_parity,subst_wordCode,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  let m := inst1 d y
  let w := wordCode m r
  ipra_rcases parity_cases m w as h | h
  · refine scalar_congr (sign_even m w h).eqSymm ?_ (.eqRefl _) (RationalSignedInteger.natCode_represents one)
    ipra_lc 2 * natEq h
  · refine scalar_congr (sign_odd m w h).eqSymm ?_ (.eqRefl _)
      (represents_negative _ _ _ (RationalSignedInteger.natCode_represents one))
    ipra_lc 2 * natEq h

#print axioms orientation_at

end LeanProofs.IPRA.Analysis.RationalAffineDeterminant
