import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialProductGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! # Reading a shifted entry of a rational polynomial with zero padding -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalEulerProduct

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode subst_sequence)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr)
open RationalDivision (multiply_zero_right)
open RationalPolynomialBuffersGaussianEmbedding (padded_inside padded_outside subst_padded)
open RationalPolynomialProductGaussianEmbedding (contribution contribution_inside contribution_outside)
open RationalArithmetic (select subst_select select_zero select_one)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def jumpValue (A N d k : PTm n) :=
  select (eqb (monus d k) zero) scalarZero (RationalPolynomialBuffersGaussianEmbedding.padded A (succ N) (monus k d))
ipra_subst jumpValue [RationalPolynomialBuffersGaussianEmbedding.subst_padded]

theorem jump_live (A N d k : PTm n) (h : Γ ⊢[PRAAx] le d k) :
    Γ ⊢[PRAAx] jumpValue A N d k ≐ RationalPolynomialBuffersGaussianEmbedding.padded A (succ N) (monus k d) :=
  select_one _ _ _ (eqb_of_eq h)

theorem jump_back (A N d k : PTm n) (h : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] jumpValue A N d k ≐ scalarZero :=
  select_zero _ _ _ (eqb_of_ne (.impI (le_lt_absurd _ Prf.hyp0 h.wk)))

theorem contribution_jump (P A N k d : PTm n) :
    Γ ⊢[PRAAx] RationalPolynomialProductGaussianEmbedding.contribution P A N k d ≐
      multiply (entry P d) (jumpValue A N d k) := by
  ipra_cases (lt_or_le k d) as [late,early]
  · exact (contribution_outside _ _ _ _ _ late).eqTrans
      ((multiply_congr (.eqRefl _) (jump_back _ _ _ _ late)).eqTrans (multiply_zero_right _)).eqSymm
  exact (contribution_inside _ _ _ _ _ early).eqTrans
    (multiply_congr (.eqRefl _) (jump_live _ _ _ _ early).eqSymm)

#print axioms jump_live
#print axioms jump_back
#print axioms contribution_jump

end LeanProofs.IPRA.Analysis.RationalEulerProduct
