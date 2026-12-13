import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFlattenLayout

/-! The shifted segment for each index i is the weighted sum of the
paths of its actual coupling power, padded to the common width. -/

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

theorem xi_flat_offset (p N A J B L k i w : PTm n)
    (hw : Γ ⊢[PRAAx] lt w (pathWidth N L)) :
    Γ ⊢[PRAAx] inst2 (offB xiFlatBody) w
      (pairT (i*pathWidth N L) (xiFlatData p N A J B L k)) ≐ xiPiece p N A J B L k i w := by
  refine (offset_at _ _ _ _).eqTrans ((xi_flat_body_at _ _ _ _ _ _ _ _).eqTrans ?_)
  have h := divide_unique (pathWidth N L) (i*pathWidth N L+w) i w
    (path_width_positive N L) (by ipra_ring) hw
  ipra_rw [h.andE₁,h.andE₂] using [subst_xiPiece]

theorem xi_flat_slice (p N A J B L k i : PTm n)
    (h : Γ ⊢[PRAAx] le (pw p (entry J i)) L) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum (offB xiFlatBody) (pathWidth N L)
      (pairT (i*pathWidth N L) (xiFlatData p N A J B L k)) ≐ xiTerm p N A J B i k := by
  let K := pw p (entry J i)
  let R := pathRadix N L
  have cap : Γ ⊢[PRAAx] le (succ (K*N)) R := (succ_monus_succ _ _).eqTrans (mul_le_mul_right N h)
  have size : Γ ⊢[PRAAx] le (pw R K) (pathWidth N L) :=
    pw_le_pw_exp (Common.one_le_succ _) h
  have inner := (padded_body_sum pathBody _ _ (pathData (entry A i) N R K k) size).eqTrans
    (padded_path_power (entry A i) N R K k cap).eqSymm
  refine Prf.eqTrans ?_ (multiply_congr (.eqRefl (entry B i)) inner)
  refine Prf.eqTrans ?_ (sum_homogeneous _ _ _ _)
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  unfold K R
  ipra_enter [hw] using [subst_pathWidth,subst_pairT,subst_xiFlatData,subst_pathData,
    subst_entry,subst_pathRadix]
  refine (xi_flat_offset _ _ _ _ _ _ _ _ _ hw).eqTrans (Prf.eqTrans ?_ (scaled_term _ _ _ _).eqSymm)
  refine multiply_congr (.eqRefl _) (Prf.eqTrans ?_ (padded_body_at _ _ _ _).eqSymm)
  ipra_rw [path_body_at] using [subst_keepPath]

#print axioms xi_flat_offset
#print axioms xi_flat_slice

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
