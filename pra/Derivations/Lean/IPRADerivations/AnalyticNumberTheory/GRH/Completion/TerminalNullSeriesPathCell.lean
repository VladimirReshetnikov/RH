import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathOuter

/-! One nonzero observation fixes the exponential residue and the
rectangle truncation. Consequently the same product formula holds over
every replacement of the prefactor, gamma table and coupling weights. -/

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

def pathCell (p D I W N A J B m R k i t : PTm n) :=
  let width := mixWidth (xiChoices p N J m) R i
  let d := quo t width
  multiply (TerminalJetExponential.scalar p D I i)
    (multiply (entry W d) (rawOuterProduct p N A J B m R i (monus k d) (rem t width)))
ipra_subst pathCell [TerminalJetExponential.subst_scalar]

theorem xi_as_product (p D I W N A J B m R k r i t X Y Z : PTm n)
    (nz : Γ ⊢[PRAAx] neg (xiCell p D I W N A J B m R k r i t ≐ scalarZero)) :
    Γ ⊢[PRAAx] xiCell p D I Z N X J Y m R k r i t ≐ pathCell p D I Z N X J Y m R k i t := by
  let M := xiChoices p N J m
  let w := mixWidth M R i
  have live := series_cell_live _ _ _ _ _ _ _ _ _ _ _ _ nz
  have low : Γ ⊢[PRAAx] lt t (succ N*w) := by
    ipra_cases (lt_or_le t (succ N*w)) as [yes,no] with [nz]
    · exact yes
    exact .botE _ (nz.impE (select_zero _ _ _ (sg_le no)))
  refine (series_cell_code p D I M (xiRowsData p N X J Y m) Z N R k r i t).eqTrans
    ((select_one _ _ _ (sg_lt low)).eqTrans ?_)
  exact multiply_congr (select_one _ _ _ (eqb_of_eq live.andE₂.andE₂.andE₁))
    (mixture_as_product p N A J B m W R i k (quo t w) (rem t w) X Y Z live.andE₂.andE₂.andE₂.andE₂)

def pathMonomial (p D I W N A J B m R k H s : PTm n) :=
  let T := seriesStride p N J m R H
  pathCell p D I W N A J B m R k (quo s T) (rem s T)
ipra_subst pathMonomial

theorem linear_as_product (p D I W N A J B m R k r H s X Y Z : PTm n)
    (nz : Γ ⊢[PRAAx] neg (linearCell p D I W N A J B m R k r H s ≐ scalarZero)) :
    Γ ⊢[PRAAx] linearCell p D I Z N X J Y m R k r H s ≐ pathMonomial p D I Z N X J Y m R k H s :=
  xi_as_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Y Z nz

#print axioms xi_as_product
#print axioms linear_as_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
