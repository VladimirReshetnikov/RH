import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexFactorProgram

/-! A single polynomial calculation checks the two auxiliary scalars
against the gamma of the original field. The product can be reduced
after convolution, even if the initial degrees exceed the field degree. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalPolynomialProduct (product_evaluation product_length)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length subst_coefficients)
open TerminalCorrectedGram (Data)
open TerminalCrossScalar (rows)
open TerminalIndexSplit (paired paired_of_product multiplies represents subst_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourceProduct (X Y d : PTm n) :=
  GaussianRationalPolynomialProduct.product (coefficients X (succ d)) (coefficients Y (succ d)) d d

def gamma (F m G X Y d : PTm n) := represents (rows F m) m G (sourceProduct X Y d) (d+d)

ipra_subst sourceProduct
ipra_subst gamma [subst_sourceProduct,subst_represents,TerminalCrossScalar.subst_rows]

theorem convolution (X Y d : PTm n) :
    Γ ⊢[PRAAx] multiplies (coefficients X (succ d)) (coefficients Y (succ d)) (sourceProduct X Y d) := by
  unfold multiplies
  ipra_enter using [subst_sourceProduct,subst_coefficients]
  exact (product_evaluation _ _ _ _ _ (coefficients_length _ _) (coefficients_length _ _)).eqSymm

theorem gamma_pair (a : Data n) (X Y d : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (g : Γ ⊢[PRAAx] gamma a.modulus a.degree a.G X Y d) :
    Γ ⊢[PRAAx] paired a.F a.G (residue a.modulus a.degree X d) (residue a.modulus a.degree Y d) a.degree :=
  paired_of_product a.F a.degree _ _ a.G (coefficients X (succ d)) (coefficients Y (succ d))
    (sourceProduct X Y d) d d (d+d) hm (coefficients_length _ _) (coefficients_length _ _)
    (product_length _ _ _ _) (representative _ _ _ _ hm) (representative _ _ _ _ hm) g (convolution _ _ _)

#print axioms convolution
#print axioms gamma_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
