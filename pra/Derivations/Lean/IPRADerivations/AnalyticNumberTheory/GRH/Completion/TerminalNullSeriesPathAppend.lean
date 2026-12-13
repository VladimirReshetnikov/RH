import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathFlatten

/-! Append one factor to a product. This allows the prefactor to be
read in the same way as the individual entries of the power expansion. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (multiply subst_multiply select subst_select select_zero select_one)
open RationalAlgebra (multiply_congr)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)
open Totatives (sg_lt sg_le)
open RationalScalarDeterminantGaussianEmbedding (product subst_product)
open RationalNormalForm (wellFormed subst_wellFormed)
open RationalArithmetic (multiply_guard)
open RationalSumConstants (multiply_one_right)
open RationalAlgebra (multiply_associative multiply_commutative)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_unique)
open GaussianRationalFubini (rowBody row_entry)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def endWeightedBody (f : PTm 2) : PTm 2 :=
  let j := var 0
  let x := var 1
  select (eqb j (fstT x)) (inst2 f j (sndT (sndT x))) (fstT (sndT x))

def endWeightedData (H b x : PTm n) := pairT H (pairT b x)
ipra_subst endWeightedData

theorem end_weighted_at (f : PTm 2) (H b x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (endWeightedBody f) j (endWeightedData H b x) ≐
      select (eqb j H) (inst2 f j x) b := by
  ipra_eval [endWeightedBody,endWeightedData,subst_select,subst_inst2]
  change Γ ⊢[PRAAx] select (eqb j H) (inst2 f j (sndT (sndT (pairT H (pairT b x))))) b ≐ _
  ipra_rw [snd_pair,snd_pair] using [subst_select,subst_inst2]

theorem end_weighted_before (f : PTm 2) (H b x j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j H) :
    Γ ⊢[PRAAx] inst2 (endWeightedBody f) j (endWeightedData H b x) ≐ inst2 f j x :=
  (end_weighted_at _ _ _ _ _).eqTrans (select_zero _ _ _ (eqb_of_ne (Common.ne_of_lt hj)))

theorem end_weighted_last (f : PTm 2) (H b x : PTm n) :
    Γ ⊢[PRAAx] inst2 (endWeightedBody f) H (endWeightedData H b x) ≐ b :=
  (end_weighted_at _ _ _ _ _).eqTrans (select_one _ _ _ (eqb_of_eq (.eqRefl _)))

theorem end_weighted_prefix (f : PTm 2) (H b x i : PTm n) (hi : Γ ⊢[PRAAx] le i H) :
    Γ ⊢[PRAAx] product (endWeightedBody f) i (endWeightedData H b x) ≐ product f i x := by
  ipra_induct_upto i using [subst_product,subst_endWeightedData]
  · exact (product_zero _ _).eqTrans (product_zero _ _).eqSymm
  · ipra_step [ih,hj] with [hi] using [subst_product,subst_endWeightedData]
    exact (product_succ _ _ _).eqTrans
      ((multiply_congr ih (end_weighted_before _ _ _ _ _ (le_trans hj hi))).eqTrans
        (product_succ _ _ _).eqSymm)

theorem end_weighted_product (f : PTm 2) (H b x : PTm n) :
    Γ ⊢[PRAAx] product (endWeightedBody f) (succ H) (endWeightedData H b x) ≐ multiply b (product f H x) :=
  (product_succ _ _ _).eqTrans ((multiply_congr (end_weighted_prefix _ _ _ _ _ (le_refl _))
    (end_weighted_last _ _ _ _)).eqTrans (multiply_commutative _ _))

#print axioms end_weighted_at
#print axioms end_weighted_before
#print axioms end_weighted_last
#print axioms end_weighted_prefix
#print axioms end_weighted_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
