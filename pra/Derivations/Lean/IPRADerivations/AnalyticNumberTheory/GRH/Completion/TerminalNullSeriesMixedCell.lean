import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedEuler

/-! Transfer the Euler law through a single convolution cell. The
index splits into the last increment and the residual degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalFiniteSum (subst_sum)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalPolynomialProductGaussianEmbedding (coefficient subst_coefficient contribution_body_at contribution_inside contribution_outside)
open RationalPolynomialBuffersGaussianEmbedding (padded_inside padded_outside subst_padded)
open RationalPolynomialProductGaussianEmbedding (contributionBody)
open GaussianRationalPolynomialProduct (data subst_data)
open RationalArithmetic (select_zero select_one)
open Totatives (sg_lt sg_le)
open GaussianRationalSyntheticBounds (natCode natCode_add subst_natCode)
open RationalArithmetic (add subst_add multiply_guard)
open RationalAlgebra (add_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode subst_sequence)
open RationalPolynomialProductGaussianEmbedding (contribution subst_contribution)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem euler_jump (P Q L N u i k : PTm n)
    (h : Γ ⊢[PRAAx] eulerPrefix P Q L N u) (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] multiply (natCode (monus k i)) (jumpValue P L i k) ≐
      multiply (natCode u) (jumpValue Q L i k) := by
  ipra_cases (lt_or_le k i) as [late,early] with [h,hk]
  · exact (multiply_congr (.eqRefl _) (jump_back _ _ _ _ late)).eqTrans ((multiply_zero_right _).eqTrans
      ((multiply_congr (.eqRefl _) (jump_back _ _ _ _ late)).eqTrans (multiply_zero_right _)).eqSymm)
  refine (multiply_congr (.eqRefl _) (jump_live _ _ _ _ early)).eqTrans (Prf.eqTrans ?_
    (multiply_congr (.eqRefl _) (jump_live _ _ _ _ early)).eqSymm)
  ipra_cases (lt_or_le L (monus k i)) as [out,ok] with [h,hk]
  · exact (multiply_congr (.eqRefl _) (padded_outside _ _ _ out)).eqTrans ((multiply_zero_right _).eqTrans
      ((multiply_congr (.eqRefl _) (padded_outside _ _ _ out)).eqTrans (multiply_zero_right _)).eqSymm)
  exact (multiply_congr (.eqRefl _) (padded_inside _ _ _ (Common.lt_succ_of_le ok))).eqTrans
    ((euler_read _ _ _ _ _ _ h (le_trans (Common.monus_le_self _ _) hk) ok).eqTrans
      (multiply_congr (.eqRefl _) (padded_inside _ _ _ (Common.lt_succ_of_le ok))).eqSymm)

theorem euler_cell (A P Q L N u i k : PTm n)
    (h : Γ ⊢[PRAAx] eulerPrefix P Q L N u) (hk : Γ ⊢[PRAAx] le k N)
    (hi : Γ ⊢[PRAAx] lt i (succ N)) :
    Γ ⊢[PRAAx] multiply (natCode k) (contribution A P L k i) ≐
      add (contribution (markWord A N) P L k i) (multiply (natCode u) (contribution A Q L k i)) := by
  refine (multiply_congr (.eqRefl _) (contribution_jump _ _ _ _ _)).eqTrans (Prf.eqTrans ?_
    (add_congr ((contribution_jump _ _ _ _ _).eqTrans
      (multiply_congr (mark_word_at A N i hi) (.eqRefl _))) (multiply_congr (.eqRefl _)
      (contribution_jump _ _ _ _ _))).eqSymm)
  have d : Γ ⊢[PRAAx] multiply (natCode k) (multiply (entry A i) (jumpValue P L i k)) ≐
      multiply (natCode (i + monus k i)) (multiply (entry A i) (jumpValue P L i k)) := by
    ipra_cases (lt_or_le k i) as [late,early]
    · have zero := (multiply_congr (.eqRefl (entry A i)) (jump_back P L _ _ late)).eqTrans (multiply_zero_right _)
      exact (multiply_congr (.eqRefl _) zero).eqTrans ((multiply_zero_right _).eqTrans
        ((multiply_congr (.eqRefl _) zero).eqTrans (multiply_zero_right _)).eqSymm)
    exact multiply_congr (by ipra_congr (natCode (var 0) : PTm 1) with [eq_add_of_le early]) (.eqRefl _)
  refine d.eqTrans ((multiply_split_nat _ _ _).eqTrans (add_congr (multiply_associative _ _ _).eqSymm ?_))
  exact (multiply_interchange _ _ _).eqTrans ((multiply_congr (.eqRefl _)
    (euler_jump _ _ _ _ _ _ _ h hk)).eqTrans (multiply_interchange _ _ _))

#print axioms euler_jump
#print axioms euler_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
