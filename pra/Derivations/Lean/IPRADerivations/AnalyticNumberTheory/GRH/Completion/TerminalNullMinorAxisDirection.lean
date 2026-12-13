import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisSum

/-! The same valid prefix family supplies the direction sum and the exact projected matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSite (prefixDiagram subst_prefixDiagram prefix_selection prefix_shape_at prefixActions
  subst_prefixActions siteValues subst_siteValues)
open MinorSubst (fitsSource subst_fitsSource)
open TerminalFillingProductAction (fillingValid subst_fillingValid)
open GaussianRationalHorner (qmul subst_qmul qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open MinorSubst (subst_assignment subst_factorProduct)
open MinorSite (direction_action subst_value)
open TerminalWeylCoefficientSplit (coefficientAgreement fillingCoordinates)
open GaussianRationalRightMapRank (rightMap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem source_sum (a : Family n) (X E G C m Q N z S V : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V a.count)
    (e : Γ ⊢[PRAAx] a.diagram ≐ prefixDiagram E m S V a.count) (ok : Γ ⊢[PRAAx] a.valid) :
    Γ ⊢[PRAAx] MinorSubst.fillingValue
      (MinorSubst.assignment X (siteValues E a.radix m Q z) G C m Q N)
      (slotFilling N S V a.count) a.count ≐ qmul (MinorSubst.factorProduct G C S V a.count)
        (sum (prefixActions X m S V a.count) a.diagram a.radix z a.count a.retained) := by
  have hd := ok.andE₂.andE₁
  have h := source_match _ _ _ _ _ (align_of_prefix _ _ _ _ _ _ e) ok
  refine (direction_sum _ _ _ _ _ _ _ _ _ _ _ _ layout (fits_of_prefix _ _ _ _ _ _ e hd)).eqTrans ?_
  refine qmul_congr (.eqRefl _) ?_
  unfold Family.retained
  ipra_congr (sum (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl (prefixActions X m S V a.count),e.eqSymm,.eqRefl a.radix,.eqRefl z,
      .eqRefl a.count,(count_match _ _ _ _ _ _ h).eqSymm] using [subst_sum]

theorem source_coefficients (a : Family n) (E b Q N m S V : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V a.count)
    (e : Γ ⊢[PRAAx] a.diagram ≐ prefixDiagram E m S V a.count) (ok : Γ ⊢[PRAAx] a.valid) :
    let L := succ (bound a b N m S V)
    Γ ⊢[PRAAx] coefficientAgreement (matrix a E b Q N m S V)
      (rightMap (projected a b N m S V) a.coefficients L a.size a.extent) L a.extent ⋏
      coefficientAgreement (projected a b N m S V)
        (fillingCoordinates (matrix a E b Q N m S V) a.coefficients L a.size a.extent) L a.size := by
  have h := align_of_prefix _ _ _ _ _ _ e
  exact .andI (marked_matrix a E b Q N m S V layout h ok)
    (projected_matrix a E b Q N m S V layout h ok)

#print axioms source_sum
#print axioms source_coefficients

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
