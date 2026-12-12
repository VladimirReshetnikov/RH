import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexResidueAction

/-! Transport the congruence rules to the rational buffers actually
used in a crossed dot product. Only the declared widths are read. -/

set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues

open_ipra
open LeanProofs.IPRA.Analysis
open RationalMonicExactEmbeddingCap (polynomial)
open RationalPolynomialBuffersGaussianEmbedding (added added_embedded_entries)
open RationalPolynomialDeterminantTermsGaussianEmbedding (coefficients_congr embedded_entries_to_codes)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length subst_coefficients)
open RationalPolynomialProductGaussianEmbedding (product product_embedded_entries)
open TerminalCrossScalar (same_remainders)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def image (F m A d : PTm n) := reduce F m (coefficients A (succ d)) d

ipra_subst image [subst_reduce,subst_coefficients]

theorem image_congr {F m A B d : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] image F m A d ≐ image F m B d :=
  congr (coefficients_congr h (.eqRefl _)) (.eqRefl _)

private theorem add_read (F m A B d : PTm n) :
    Γ ⊢[PRAAx] image F m (added A B (succ d)) d ≐ reduce F m
      (GaussianRationalPolynomialBuffers.added (coefficients A (succ d)) (coefficients B (succ d)) (succ d)) d :=
  same_remainders (polynomial F m) _ _ m (succ d) (embedded_entries_to_codes _ _ _ (added_embedded_entries _ _ _))

private theorem mul_read (F m A B d e : PTm n) :
    Γ ⊢[PRAAx] image F m (product A B d e) (d+e) ≐ reduce F m
      (GaussianRationalPolynomialProduct.product (coefficients A (succ d)) (coefficients B (succ e)) d e) (d+e) :=
  same_remainders (polynomial F m) _ _ m (succ (d+e))
    (embedded_entries_to_codes _ _ _ (product_embedded_entries _ _ _ _))

theorem image_add {F m A B U V d : PTm n} (hm : Γ ⊢[PRAAx] le one m)
    (x : Γ ⊢[PRAAx] image F m A d ≐ image F m U d) (y : Γ ⊢[PRAAx] image F m B d ≐ image F m V d) :
    Γ ⊢[PRAAx] image F m (added A B (succ d)) d ≐ image F m (added U V (succ d)) d :=
  (add_read _ _ _ _ _).eqTrans ((plus hm (coefficients_length _ _) (coefficients_length _ _)
    (coefficients_length _ _) (coefficients_length _ _) x y).eqTrans (add_read _ _ _ _ _).eqSymm)

theorem image_mul {F m A B U V d e : PTm n} (hm : Γ ⊢[PRAAx] le one m)
    (x : Γ ⊢[PRAAx] image F m A d ≐ image F m U d) (y : Γ ⊢[PRAAx] image F m B e ≐ image F m V e) :
    Γ ⊢[PRAAx] image F m (product A B d e) (d+e) ≐ image F m (product U V d e) (d+e) :=
  (mul_read _ _ _ _ _ _).eqTrans ((multiply hm (coefficients_length _ _) (coefficients_length _ _)
    (coefficients_length _ _) (coefficients_length _ _) x y).eqTrans (mul_read _ _ _ _ _ _).eqSymm)

#print axioms image_add
#print axioms image_mul

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues
