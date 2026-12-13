import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFlattenPower

/-! A padded prefix of any rational sum can be used in a wider
rectangle. The additional terms vanish in the original code. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append subst_append digit_new digit_before)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalPolynomialBuffersGaussianEmbedding (padded padded_inside padded_outside subst_padded)
open RationalPolynomialPowers (powerPrefix subst_powerPrefix prefix_zero prefix_succ power)
open RationalPolynomialProductGaussianEmbedding
  (contribution contribution_inside contribution_outside product_lookup product subst_product)
open RationalFiniteSum (subst_sum)
open TerminalJetChain (sum_of_zero)
open RationalPolynomialProductGaussianEmbedding (coefficient_zero coefficient_succ subst_coefficient)
open RationalGaussianRealPart (rational_sum_zero)
open TerminalJetExponential (add_zero_right)
open RationalFiniteSum (sum_well_formed)
open Totatives (sg_lt sg_le)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_unique divide_spec)
open RationalSumLinearity (scaled_term sum_homogeneous scaledBody)
open GaussianRationalFiniteProduct (offset_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def keepPath (w M z : PTm n) := select (Signum.sg (monus M w)) scalarZero z
ipra_subst keepPath [Signum.sg]

def paddedBody (f : PTm 2) : PTm 2 :=
  keepPath (var 0) (fstT (var 1)) (inst2 f (var 0) (sndT (var 1)))

theorem padded_body_at (f : PTm 2) (w M x : PTm n) :
    Γ ⊢[PRAAx] inst2 (paddedBody f) w (pairT M x) ≐ keepPath w M (inst2 f w x) := by
  unfold paddedBody
  rw [inst2]
  simp only [subst_keepPath,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [subst_keepPath,subst_inst2]

theorem padded_body_tail (f : PTm 2) (M x t : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum (paddedBody f) (M+t) (pairT M x) ≐
      RationalFiniteSum.sum f M x := by
  ipra_induct_upto t using [subst_sum,subst_pairT]
  · refine (RationalSumSegments.sum_congr _ (add_zero _) (.eqRefl _)).eqTrans ?_
    refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
    ipra_enter [hi] using [subst_pairT]
    exact (padded_body_at _ _ _ _).eqTrans (select_one _ _ _ (sg_lt hi))
  · ipra_step [ih,_hi] using [subst_sum,subst_pairT]
    refine (RationalSumSegments.sum_congr _ (add_succ _ _) (.eqRefl _)).eqTrans ?_
    refine (RationalFiniteSum.sum_succ _ _ _).eqTrans ?_
    refine (RationalAlgebra.add_congr ih ?_).eqTrans (add_zero_right _ (sum_well_formed _ _ _))
    exact (padded_body_at _ _ _ _).eqTrans (select_zero _ _ _ (sg_le (le_add_right _ _)))

theorem padded_body_sum (f : PTm 2) (M W x : PTm n) (h : Γ ⊢[PRAAx] le M W) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum (paddedBody f) W (pairT M x) ≐ RationalFiniteSum.sum f M x :=
  (RationalSumSegments.sum_congr _ (eq_add_of_le h) (.eqRefl _)).eqTrans (padded_body_tail _ _ _ _)

#print axioms padded_body_at
#print axioms padded_body_tail
#print axioms padded_body_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
