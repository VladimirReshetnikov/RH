import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathProduct

/-! A live source discharges the initial path test and the prefactor
cutoff for every sample. The outer product has no value-dependent tests. -/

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
variable {n : ℕ} {Γ : List (Fm PTm n)}

def rawOuterProduct (p N A J B m R i k t : PTm n) :=
  let M := xiChoices p N J m
  let v := routeWord M R i k t
  pickProduct pathRows M i (picksWord M i t) (xiWalk p N A J B m R v)
ipra_subst rawOuterProduct

theorem outer_as_product (p N A J B m R i k t X Y : PTm n)
    (nz : Γ ⊢[PRAAx] neg (xiOuterTerm p N A J B m R i k t ≐ scalarZero)) :
    Γ ⊢[PRAAx] xiOuterTerm p N X J Y m R i k t ≐ rawOuterProduct p N X J Y m R i k t := by
  have q := xi_outer_live _ _ _ _ _ _ _ _ _ _ nz
  refine (decode_term xiRows (xiChoices p N J m) (xiRowsData p N X J Y m) N R i k t).eqTrans ?_
  exact (select_one _ _ _ (eqb_of_eq q.andE₁)).eqTrans
    (path_pick_product _ _ _ _ _ _ _ _ _ _ X Y q.andE₂.andE₂)

theorem mixture_as_product (p N A J B m W R i k d t X Y Z : PTm n)
    (nz : Γ ⊢[PRAAx] neg
      (mixPiece (xiChoices p N J m) (xiRowsData p N A J B m) W N R i k d t ≐ scalarZero)) :
    Γ ⊢[PRAAx] mixPiece (xiChoices p N J m) (xiRowsData p N X J Y m) Z N R i k d t ≐
      multiply (entry Z d) (rawOuterProduct p N X J Y m R i (monus k d) t) := by
  have q := mixed_live p N A J B m W R i k d t nz
  exact multiply_congr (select_one _ _ _ (eqb_of_eq q.andE₁))
    (outer_as_product _ _ _ _ _ _ _ _ _ _ X Y q.andE₂.andE₂)

#print axioms outer_as_product
#print axioms mixture_as_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
