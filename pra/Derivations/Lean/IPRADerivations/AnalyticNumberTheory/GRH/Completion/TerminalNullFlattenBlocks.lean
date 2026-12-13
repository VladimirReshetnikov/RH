import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFlattenState
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumSegments

/-! Partition all paths by the high digit. Each block is a shifted
copy of a prefix of width B^i. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (A N B i k : PTm n)

def pathData (A N B i k : PTm n) :=
  pairT (pairT A N) (pairT B (pairT i k))
ipra_subst pathData

def pathBody : PTm 2 :=
  let x := var 1
  let y := sndT (sndT x)
  pathValue (fstT (fstT x)) (sndT (fstT x)) (fstT (sndT x)) (var 0) (fstT y) (sndT y)

def pathSum (A N B i k : PTm n) :=
  RationalFiniteSum.sum pathBody (pw B i) (pathData A N B i k)
ipra_subst pathSum

theorem path_body_at (w : PTm n) :
    Γ ⊢[PRAAx] inst2 pathBody w (pathData A N B i k) ≐ pathValue A N B w i k := by
  ipra_eval [pathBody,pathData,subst_pathValue]

def pathSlice (A N B i k d : PTm n) :=
  RationalFiniteSum.sum (offB pathBody) (pw B i) (pairT (d*pw B i) (pathData A N B (succ i) k))
ipra_subst pathSlice

def pathBlocks (A N B i k d : PTm n) :=
  RationalFiniteSum.sum pathBody (d*pw B i) (pathData A N B (succ i) k)
ipra_subst pathBlocks

theorem path_blocks_step (d : PTm n) :
    Γ ⊢[PRAAx] pathBlocks A N B i k (succ d) ≐
      RationalArithmetic.add (pathBlocks A N B i k d) (pathSlice A N B i k d) :=
  (RationalSumSegments.sum_congr _ (succ_mul _ _) (.eqRefl _)).eqTrans
    (RationalSumSegments.split _ _ _ _)

#print axioms path_body_at
#print axioms path_blocks_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
