import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalGraphResponse
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalCompressedTable
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalMonicResidueLinear

/-! # Compression commutes with constant right changes

At each inner dimension, the next summand is a polynomial times
a constant. Linearity of the remainder lets us reduce either the
whole sum or each polynomial separately. -/

set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 9100

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qadd qmul qzero evaluate)
open GaussianRationalMonicReduction (evaluate_congr remainder_length)
open GaussianRationalPolynomialBuffers (zeros_evaluation)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open RationalGaussianEmbedding (embed)
open RationalMonicResidues (reduce reduce_zero reduce_linear linear_evaluation)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length)
open RationalScalarRows (rows compress compressedTable compressed_at compress_evaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {m h k d t i : PTm n}

theorem compress_zero (F A e z : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] le m (succ d))
    (v : Γ ⊢[PRAAx] .all (value (Syn.shift A) (Syn.shift e) (var 0) ≐ qzero)) :
    Γ ⊢[PRAAx] value (compress F m A e d) d z ≐ qzero := by
  have r := reduce_zero (Γ := Γ) (rows F m) m (coefficients A (succ e)) e hm (coefficients_length _ _)
    (by simpa only [Syn.shift,value,RationalPolynomialGaussianEmbedding.subst_coefficients,
      PTm.subst_succ] using v)
  exact (compress_evaluation _ _ _ _ _ _ hm hd).eqTrans
    ((evaluate_congr r (.eqRefl _)).eqTrans (zeros_evaluation _ _))

theorem compress_linear (F A B C s e z : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] le m (succ d))
    (v : Γ ⊢[PRAAx] .all (value (Syn.shift C) (Syn.shift e) (var 0) ≐
      qadd (value (Syn.shift A) (Syn.shift e) (var 0))
        (qmul (value (Syn.shift B) (Syn.shift e) (var 0)) (Syn.shift s)))) :
    Γ ⊢[PRAAx] value (compress F m C e d) d z ≐
      qadd (value (compress F m A e d) d z) (qmul (value (compress F m B e d) d z) s) := by
  have r := reduce_linear (Γ := Γ) (rows F m) m (coefficients A (succ e))
    (coefficients B (succ e)) (coefficients C (succ e)) s e hm
    (coefficients_length _ _) (coefficients_length _ _) (coefficients_length _ _)
    (by simpa only [Syn.shift,value,RationalPolynomialGaussianEmbedding.subst_coefficients,
      PTm.subst_succ] using v)
  refine (compress_evaluation _ _ _ _ _ _ hm hd).eqTrans ((evaluate_congr r (.eqRefl _)).eqTrans ?_)
  refine (linear_evaluation _ _ _ _ _ (remainder_length _ _ _ _) (remainder_length _ _ _ _)).eqTrans ?_
  exact qadd_congr (compress_evaluation _ _ _ _ _ _ hm hd).eqSymm
    ((qmul_commutative _ _).eqTrans (qmul_congr (compress_evaluation _ _ _ _ _ _ hm hd).eqSymm (.eqRefl _)))

theorem change_compression_prefix (F D B e z : PTm n) {r l : PTm n} (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] le m (succ d)) (hj : Γ ⊢[PRAAx] le r l)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] value (compress F m (cell (changeTable D B h r k e) t i) e d) d z ≐
      value (cell (changeTable (compressedTable F m D h l e d) B h r k d) t i) d z := by
  ipra_induct_upto r
  · refine (compress_zero _ _ _ _ hm hd ?_).eqTrans (value_zero _ _ _ _ ht hi).eqSymm
    ipra_enter with [ht,hi]
    exact value_zero _ _ _ _ ht hi
  · ipra_step [ih,hj'] with [hm,hd,ht,hi,hj]
    ipra_scope u sh Δ shifting [F,D,B,e,z,h,k,t,i]
    refine (compress_linear _ (cell (changeTable D' B' h' u k' e') t' i') (cell D' t' u)
      _ (embed (cell B' u i')) _ _ hm hd ?_).eqTrans (Prf.eqTrans ?_ (value_succ _ _ _ _ _ ht hi).eqSymm)
    · ipra_enter with [ht,hi]
      exact value_succ _ _ _ _ _ ht hi
    exact qadd_congr ih (qmul_congr
      (RationalPolynomialDot.congr (compressed_at _ _ _ _ _ _ _ _ _ ht (le_trans hj' hj))).eqSymm (.eqRefl _))

theorem change_compression (F D B r e z : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] le m (succ d)) (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] value (compress F m (cell (changeTable D B h r k e) t i) e d) d z ≐
      value (cell (changeTable (compressedTable F m D h r e d) B h r k d) t i) d z :=
  change_compression_prefix _ _ _ _ _ hm hd (le_refl r) ht hi

#print axioms change_compression_prefix
#print axioms change_compression

end LeanProofs.IPRA.Analysis.RationalGraphColumns
