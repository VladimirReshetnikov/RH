import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants
import IPRADerivations.Core.InductTactics

/-! The real-axis embedding of natural numbers preserves finite sums and products. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.GaussianNatural

open_ipra
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianRealPart (embed_congr embed_sum embedBody)
open RationalGaussianEmbedding (embed embed_multiply subst_embed)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_congr natCode_multiply)
open GaussianRationalFiniteProduct (qprod subst_qprod)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def visibleNat (z : PTm n) := embed (natCode z)
ipra_subst visibleNat

theorem visible_congr {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] visibleNat x ≐ visibleNat y :=
  embed_congr (natCode_congr h)

theorem visible_mul (a b : PTm n) :
    Γ ⊢[PRAAx] visibleNat (a*b) ≐ qmul (visibleNat a) (visibleNat b) :=
  (embed_congr (natCode_multiply a b).eqSymm).eqTrans (embed_multiply _ _)

theorem visible_sum (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] visibleNat (ap2 (sumF f) N x) ≐
      GaussianRationalFiniteSum.sum (embedBody (natCode f)) N x :=
  (embed_congr (RationalSumConstants.sum_nat_codes _ _ _).eqSymm).eqTrans (embed_sum _ _ _)

theorem visible_product (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] visibleNat (ap2 (prodF f) N x) ≐ qprod (visibleNat f) N x := by
  ipra_induct_upto N using [subst_visibleNat,subst_qprod]
  · exact (visible_congr (prod_zero f x)).eqTrans (RationalGaussianEmbedding.embed_one.eqTrans
      (GaussianRationalFiniteProduct.product_zero _ _).eqSymm)
  · ipra_step [ih,_hi] using [subst_visibleNat,subst_qprod]
    refine (visible_congr (prod_succ _ _ _)).eqTrans ((visible_mul _ _).eqTrans
      (Prf.eqTrans ?_ (GaussianRationalFiniteProduct.product_succ _ _ _).eqSymm))
    refine qmul_congr ih ?_
    simp only [inst2,subst_visibleNat]
    exact .eqRefl _

#print axioms visible_congr
#print axioms visible_mul
#print axioms visible_sum
#print axioms visible_product

end LeanProofs.IPRA.Analysis.GaussianNatural
