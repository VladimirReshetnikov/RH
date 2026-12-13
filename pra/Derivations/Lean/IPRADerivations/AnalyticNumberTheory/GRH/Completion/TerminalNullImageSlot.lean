import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullImageRetained

/-! Extract the substituted coefficient as one finite sum over the retained selections. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul evaluate subst_evaluate)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalFiniteSum (sum subst_sum sum_multiply multiplyBody multiply_body_at)
open GaussianRationalMonicReduction (evaluate_congr)
open TerminalFillingPolynomialRows (rowPolynomial subst_rowPolynomial)
open TerminalFillingTraceLabelCounts (traceHeightSum subst_traceHeightSum)
open MinorSubst
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open GaussianRationalHorner (canonical_congr)
open GaussianRationalFiniteSum (sum_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rightData (Y G C m S V r : PTm n) :=
  weightData Y m S V r (factorProduct G C S V r)
ipra_subst rightData [subst_weightData,subst_factorProduct]

theorem image_grid (Y G C m Q N S V r H : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r) :
    let b := succ (traceHeightSum V r r)
    Γ ⊢[PRAAx] onGrid weight (family false N m S V r) b r (rightData Y G C m S V r)
      (wordCount m V r) (slotImage Y G C m Q N S V r) H := by
  dsimp only
  unfold onGrid
  ipra_enter [_hs] with [layout,fits] using [subst_data,subst_family,subst_rightData,subst_wordCount,
    subst_traceHeightSum,subst_slotImage,subst_slotLayout,subst_fitsSource]
  ipra_scope s sh Δ shifting [Y,G,C,m,Q,N,S,V,r]
  exact (MonomialValue.image_expansion _ _ _ _ _ _ _ _ _ _ layout fits).eqTrans
    (retained_samples (succ (traceHeightSum V' r' r')) (GaussianRationalFiniteGridIdentity.gridPoint s)
      Q' N' m' S' V' r' Y' (factorProduct G' C' S' V' r') layout fits)

theorem image_coefficient (Y G C m Q N S V r e : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r) :
    let d := traceHeightSum V r r
    let L := d * pw (succ d) (volume Q N m)
    Γ ⊢[PRAAx] exponentCoefficient (slotImage Y G C m Q N S V r) L e ≐
      sum (terms weight) (wordCount m V r)
        (pairT e (data (family false N m S V r) (succ d) r (rightData Y G C m S V r))) := by
  intro d L
  exact exact_coefficient _ _ _ _ _ _ _ _ _ (slot_image_length Y G C m Q N S V r)
    (canonical_congr (slot_image_coefficient Y G C m Q N S V r e) (sum_canonical _ _ _))
    (image_grid Y G C m Q N S V r _ layout fits)

#print axioms image_grid
#print axioms image_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout
