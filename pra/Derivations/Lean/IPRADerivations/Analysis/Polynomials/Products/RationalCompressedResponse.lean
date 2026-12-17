import IPRADerivations.Analysis.Polynomials.Products.RationalCompressedChange
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalMonicResidueTable

/-! # Preserve a polynomial response on the selected columns

Only the first k columns enter the hypothesis. The table being
compressed may have further unrestricted columns. -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 9100

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMonicReduction (evaluate_congr)
open RationalGaussianEmbedding (embed_congr embed_equal)
open RationalMatrixAlgebra (matEq matEq_at matMul subst_matEq subst_matMul)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalMonicResidues (image)
open RationalPolynomialGaussianEmbedding (coefficients coefficient_lookup)
open RationalScalarRows (rows same_remainders compressedTable compressed_at compress_evaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {F m A D W h L k l e d t i u : PTm n}

theorem response_at (act : Γ ⊢[PRAAx] response A D W h L k e)
    (hu : Γ ⊢[PRAAx] lt u (succ e)) :
    Γ ⊢[PRAAx] matEq (slice A h k u) (matMul (slice D h L u) W h L k) h k := by
  ipra_elim act at u with [hu] using [response,subst_matEq,subst_matMul,subst_slice]

theorem response_coefficient (act : Γ ⊢[PRAAx] response A D W h L k e)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i k) (hu : Γ ⊢[PRAAx] lt u (succ e)) :
    Γ ⊢[PRAAx] entry (coefficients (cell A t i) (succ e)) u ≐
      entry (coefficients (cell (changeTable D W h L k e) t i) (succ e)) u := by
  have same := embed_equal _ _ (matEq_at (response_at act hu) ht hi)
  refine (coefficient_lookup _ _ _ hu).eqTrans (Prf.eqTrans ?_ (coefficient_lookup _ _ _ hu).eqSymm)
  exact (embed_congr (slice_at _ _ ht hi)).eqSymm.eqTrans
    (same.eqTrans (embed_congr (changeTable_at _ _ _ ht hi hu)).eqSymm)

theorem response_residue (F m : PTm n) (act : Γ ⊢[PRAAx] response A D W h L k e)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] image F m (cell A t i) e ≐ image F m (cell (changeTable D W h L k e) t i) e := by
  refine same_remainders (polynomial F m) _ _ m (succ e) ?_
  ipra_enter [hu] with [act,ht,hi] using [subst_response]
  exact response_coefficient act ht hi hu

theorem compressed_value (z : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] le m (succ d)) (hk : Γ ⊢[PRAAx] le k l)
    (act : Γ ⊢[PRAAx] response A D W h L k e)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] value (cell (compressedTable F m A h l e d) t i) d z ≐
      value (cell (changeTable (compressedTable F m D h L e d) W h L k d) t i) d z := by
  have r := response_residue (rows F m) m act ht hi
  refine (RationalPolynomialDot.congr (compressed_at _ _ _ _ _ _ _ _ _ ht
    (lt_of_lt_of_le hi hk))).eqTrans ?_
  refine (compress_evaluation _ _ _ _ _ _ hm hd).eqTrans ((evaluate_congr r (.eqRefl _)).eqTrans ?_)
  exact (compress_evaluation _ _ _ _ _ _ hm hd).eqSymm.eqTrans
    (change_compression _ _ _ _ _ _ hm hd ht hi)

theorem compressed_response (F d : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] le m (succ d)) (hk : Γ ⊢[PRAAx] le k l)
    (act : Γ ⊢[PRAAx] response A D W h L k e) :
    Γ ⊢[PRAAx] response (compressedTable F m A h l e d) (compressedTable F m D h L e d) W h L k d := by
  apply response_of_values
  unfold responseValues
  ipra_enter [ht,hi] with [hm,hd,hk,act] using [subst_response]
  ipra_enter [] with [hm,hd,hk,act,ht,hi] using [subst_response]
  exact compressed_value _ hm hd hk act ht hi

#print axioms compressed_response

end LeanProofs.IPRA.Analysis.RationalGraphColumns
