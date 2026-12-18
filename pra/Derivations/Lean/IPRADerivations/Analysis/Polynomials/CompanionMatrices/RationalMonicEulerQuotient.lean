import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicEulerRows
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicInverseCheck
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConstantRows

/-! Recover both quotients used to lift a solved column to a Bézout
identity. All three products are evaluated at arbitrary Gaussian
rationals, including points off the root set. -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEulerQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (monic_head monic_length rowShape values_length)
open GaussianRationalEulerDerivative (eulerCoefficients euler_length)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMonicReduction (reducedQuotient reduction_evaluation constant evaluate_congr)
open GaussianRationalSyntheticDivision (qone qadd_congr)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalMonicScalarRemainderSpecialization (scalarRows scalar_remainder)
open RationalMonicSplitProduct (productRemainder)
open RationalScalarRows (rows)
open RationalMonicEulerRows (table element euler ready)
open RationalMonicInverseCheck (witness fixes)
open RationalMonicRepresentation (regular)
open private product_evaluation remainder_input from IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicSplitProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

def original (P m : PTm n) := polynomial (rows P m) m
def eulerQuotient (P m : PTm n) :=
  reducedQuotient (original P m) (scalarRows (table P m) (succ m)) m m
def expanded (G H m : PTm n) :=
  scalarRows (RationalBivariatePolynomialProductGaussianEmbedding.product G H (pred m) (pred m) zero zero)
    (succ (pred m+pred m))
def productQuotient (F G H m : PTm n) :=
  reducedQuotient (polynomial F m) (expanded G H m) m (pred m+pred m)

ipra_subst original [RationalScalarRows.subst_rows]
ipra_subst eulerQuotient
ipra_subst expanded
ipra_subst productQuotient

theorem residue (P m z : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] evaluate (eulerCoefficients (original P m) m) z ≐
      qadd (qmul (evaluate (original P m) z) (evaluate (eulerQuotient P m) z))
        (evaluate (scalarRows (element P m) m) z) := by
  let C := original P m
  let A := scalarRows (table P m) (succ m)
  have read := euler (Γ := Γ) P m
  have h := reduction_evaluation C A m m z hm (monic_length _ _ _) (monic_head _ _ _) (values_length _ _ _)
  have rem := scalar_remainder _ _ _ _ (ready P m hm)
  exact (evaluate_congr read.eqSymm (.eqRefl z)).eqTrans
    (h.eqTrans (qadd_congr (.eqRefl _) (evaluate_congr rem.eqSymm (.eqRefl _))))

theorem quotient (F G H m z : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] qmul (evaluate (scalarRows G m) z) (evaluate (scalarRows H m) z) ≐
      qadd (qmul (evaluate (polynomial F m) z) (evaluate (productQuotient F G H m) z))
        (evaluate (scalarRows (productRemainder F G H m) m) z) := by
  have h := reduction_evaluation (polynomial F m) (expanded G H m) m (pred m+pred m) z hm
    (monic_length _ _ _) (monic_head _ _ _) (values_length _ _ _)
  have rem := scalar_remainder _ _ _ _ (remainder_input F G H m hm len hf)
  exact (product_evaluation G H m z hm).eqSymm.eqTrans
    (h.eqTrans (qadd_congr (.eqRefl _) (evaluate_congr rem.eqSymm (.eqRefl _))))

theorem unit (F G m z : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (rank : Γ ⊢[PRAAx] regular (RationalMonicScalarNorm.multiplicationMatrix F G m) m) :
    let H := witness F G m
    Γ ⊢[PRAAx] qmul (evaluate (scalarRows G m) z) (evaluate (scalarRows H m) z) ≐
      qadd (qmul (evaluate (polynomial F m) z) (evaluate (productQuotient F G H m) z))
        (evaluate (constant qone m) z) := by
  intro H
  let R := productRemainder F G H m
  have fixed := fixes F G m hm len hf hg rank
  have vals := RationalMonicUnit.coefficients F R m fixed
  have e := RationalMonicConstantRows.Unit.values R m hm vals
  exact (quotient F G H m z hm len hf).eqTrans
    (qadd_congr (.eqRefl _) (evaluate_congr e (.eqRefl z)))

#print axioms residue
#print axioms unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEulerQuotient

namespace LeanProofs.IPRA.Analysis.RationalMonicEulerQuotient

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEulerQuotient
  (original eulerQuotient expanded productQuotient subst_original subst_eulerQuotient
    subst_expanded subst_productQuotient residue quotient unit)

end LeanProofs.IPRA.Analysis.RationalMonicEulerQuotient
