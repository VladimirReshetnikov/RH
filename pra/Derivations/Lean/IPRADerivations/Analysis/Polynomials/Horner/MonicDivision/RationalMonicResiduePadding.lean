import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalMonicResidueTable
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialPadding
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalCompressedTable

/-! # Congruence for shortened and padded polynomial tables

Reduce to any width that fits the residues. Doubling the width
with leading zeros preserves the entrywise congruence. -/

set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalMonicResidues

open_ipra
open GaussianPolynomialMonicCompanion (monic_length monic_head)
open GaussianPolynomialDeterminantTerms (cell)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalPolynomialDot (value)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length)
open RationalPolynomialPadding (pad pad_cell padded)
open RationalScalarRows (compressedTable compressed_at compress_evaluation same_reduction rows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem padded_entries {F m A B d h k : PTm n} (hm : Γ ⊢[PRAAx] le one m)
    (e : Γ ⊢[PRAAx] entries F m A B d h k) :
    Γ ⊢[PRAAx] entries F m (pad A d h k) (pad B d h k) (d+d) h k := by
  unfold entries line
  ipra_enter [hi,hj] with [hm,e] using [subst_entries]
  refine (image_congr (pad_cell _ _ _ _ _ _ hi hj)).eqTrans ?_
  refine Prf.eqTrans ?_ (image_congr (pad_cell _ _ _ _ _ _ hi hj)).eqSymm
  exact image_mul hm (read e hi hj) (.eqRefl _)

theorem compressed_cell (F m A h k d i j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] le m (succ d)) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] image (rows F m) m (cell (pad (compressedTable F m A h k (d+d) d) d h k) i j) (d+d) ≐
      image (rows F m) m (cell A i j) (d+d) := by
  refine same_reduction (polynomial (rows F m) m) m (coefficients (cell A i j) (succ (d+d))) (d+d)
    (coefficients _ (succ (d+d))) (d+d) hm (monic_length _ _ _) (monic_head _ _ _) (coefficients_length _ _) ?_
  ipra_enter with [hm,hd,hi,hj]
  exact (padded _ _ _ _ _ _ _ hi hj).eqTrans
    ((RationalPolynomialDot.congr (compressed_at _ _ _ _ _ _ _ _ _ hi hj)).eqTrans
      (compress_evaluation _ _ _ _ _ _ hm hd))

theorem compressed_entries (F m A h k e d : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] le m (succ d)) (hw : Γ ⊢[PRAAx] e ≐ d+d) :
    Γ ⊢[PRAAx] entries (rows F m) m (pad (compressedTable F m A h k e d) d h k) A e h k := by
  ipra_rw [hw]
  unfold entries line
  ipra_enter [hi,hj] with [hm,hd]
  exact compressed_cell _ _ _ _ _ _ _ _ hm hd hi hj

#print axioms padded_entries
#print axioms compressed_cell
#print axioms compressed_entries

end LeanProofs.IPRA.Analysis.RationalMonicResidues
