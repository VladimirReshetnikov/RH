import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathAppend

/-! All sample-dependent entries fit into one scalar product. Its
last factor is the coefficient of the prefactor polynomial. The length
depends on the order and the common exponent table only. -/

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

def cellOrder (p N J m R H s : PTm n) := quo s (seriesStride p N J m R H)
ipra_subst cellOrder

def atomCount (p J m i : PTm n) := succ (i * succ (repeatedCount p J m))
ipra_subst atomCount

def atomBody := endWeightedBody (rectangleBody pathGrid)

def atomData (p W N A J B m R k i t : PTm n) :=
  let M := xiChoices p N J m
  let w := mixWidth M R i
  let d := quo t w
  let u := picksWord M i (rem t w)
  let v := routeWord M R i (monus k d) (rem t w)
  let L := repeatedCount p J m
  let x := gridInputs p N A J B m R v u
  endWeightedData (i * succ L) (entry W d) (pairT (succ L) x)
ipra_subst atomData

def atomProduct (p W N A J B m R k i t : PTm n) :=
  product atomBody (atomCount p J m i) (atomData p W N A J B m R k i t)
ipra_subst atomProduct

theorem path_cell_flat (p D I W N A J B m R k i t : PTm n)
    (ht : Γ ⊢[PRAAx] lt (rem t (mixWidth (xiChoices p N J m) R i)) (mixWidth (xiChoices p N J m) R i)) :
    Γ ⊢[PRAAx] pathCell p D I W N A J B m R k i t ≐
      multiply (TerminalJetExponential.scalar p D I i) (atomProduct p W N A J B m R k i t) := by
  refine multiply_congr (.eqRefl _) (Prf.eqTrans ?_ (end_weighted_product _ _ _ _).eqSymm)
  exact multiply_congr (.eqRefl _) (outer_as_rectangle _ _ _ _ _ _ _ _ _ _ ht)

theorem xi_flat_product (p D I W N A J B m R k r i t X Y Z : PTm n)
    (nz : Γ ⊢[PRAAx] neg (xiCell p D I W N A J B m R k r i t ≐ scalarZero)) :
    Γ ⊢[PRAAx] xiCell p D I Z N X J Y m R k r i t ≐
      multiply (TerminalJetExponential.scalar p D I i) (atomProduct p Z N X J Y m R k i t) :=
  (xi_as_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Y Z nz).eqTrans
    (path_cell_flat _ _ _ _ _ _ _ _ _ _ _ _ _ (series_cell_live _ _ _ _ _ _ _ _ _ _ _ _ nz).andE₂.andE₁)

#print axioms path_cell_flat
#print axioms xi_flat_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
