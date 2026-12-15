import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.ZeroPadding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFlattenPower

/-! Each index of the flattened weighted power sum resolves into a
coupling choice and a cumulative-degree word by division and remainder. -/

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

export RationalSumPadding (keepPath subst_keepPath paddedBody padded_body_at padded_body_tail padded_body_sum)

def pathRadix (N L : PTm n) := succ (L*N)
def pathWidth (N L : PTm n) := pw (pathRadix N L) L
ipra_subst pathRadix
ipra_subst pathWidth

def xiPiece (p N A J B L k i w : PTm n) :=
  let K := pw p (entry J i)
  let R := pathRadix N L
  multiply (entry B i) (keepPath w (pw R K) (pathValue (entry A i) N R w K k))
ipra_subst xiPiece

def xiFlatData (p N A J B L k : PTm n) :=
  pairT (xiData p N A J B) (pairT L k)
ipra_subst xiFlatData

def xiFlatBody : PTm 2 :=
  let x := fstT (var 1)
  let v := fstT x
  let y := sndT x
  let z := sndT y
  let L := fstT (sndT (var 1))
  let k := sndT (sndT (var 1))
  let W := pathWidth (sndT v) L
  xiPiece (fstT v) (sndT v) (fstT y) (fstT z) (sndT z) L k (quo (var 0) W) (rem (var 0) W)

def xiFlatSum (p N A J B L k m : PTm n) :=
  RationalFiniteSum.sum xiFlatBody (m*pathWidth N L) (xiFlatData p N A J B L k)
ipra_subst xiFlatSum

theorem xi_flat_body_at (p N A J B L k t : PTm n) :
    let W := pathWidth N L
    Γ ⊢[PRAAx] inst2 xiFlatBody t (xiFlatData p N A J B L k) ≐
      xiPiece p N A J B L k (quo t W) (rem t W) := by
  intro W
  ipra_eval [xiFlatBody,xiFlatData,xiData,subst_xiPiece,subst_pathWidth]

theorem path_width_positive (N L : PTm n) : Γ ⊢[PRAAx] le one (pathWidth N L) :=
  pw_one_le (Common.one_le_succ _) _

#print axioms xi_flat_body_at
#print axioms path_width_positive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
