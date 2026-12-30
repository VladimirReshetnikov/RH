import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSynthesisBound
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMultiplierRate

/-! # A logarithmic bound for the normalized assembly determinant

Per column, the length of each list contributes at most twice
its logarithm. The scalar in front of the operator, the squared
operator bound of one piece and the normalization each contribute
once. The final ceiling costs a single rounding unit. -/

set_option autoImplicit false
set_option maxHeartbeats 2650000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRowProducts

open_ipra

open LeanProofs.IPRA.IntOrder (zabs zabs_ofNat)
open GaussianRationalMetric (bounded)
open RationalDivision (positive positive_nonzero divide)
open RationalGaussianEmbedding (bounded_fraction_iff embed)
open RationalIntegerNormalization (normalize)
open RationalLiftCompression (multiplier pairing multiplier_bound_of_rates)
open RationalLogarithmRate (under subst_under under_multiply rational_under product top bottom)
open RationalOrderLaws (positive_mul positive_nonneg)
open RationalPrimeValuation (nonzero)
open RationalRepresentationOrder (positive_natCode_of_pos)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSignedInteger (natCode natCode_represents)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h w E : PTm 2}
  {c N t D G H V m s k x R A : PTm n} {a b f g price : ZT n}

theorem under_count (h : Γ ⊢[PRAAx] under N one D a) :
    Γ ⊢[PRAAx] under (zabs (numeratorOf (natCode N))) (denominatorOf (natCode N)) D a := by
  have cap := bounded_fraction_iff (Γ := Γ) N (le_refl one) (le_refl one) (natCode_represents N)
  exact rational_under _ _ _ _ _ (positive_nonzero (positive_natCode_of_pos h.andE₁.andE₁))
    (cap.iffMpr (by
      ipra_rw [zabs_ofNat]
      exact le_refl _)) h

theorem cap_rate (hd : Γ ⊢[PRAAx] le one D)
    (scalar : Γ ⊢[PRAAx] under (zabs (numeratorOf c)) (denominatorOf c) D a)
    (count : Γ ⊢[PRAAx] under N one D b)
    (piece : Γ ⊢[PRAAx] under (zabs (numeratorOf t)) (denominatorOf t) D f) :
    let u := operatorCap c N t
    Γ ⊢[PRAAx] under (zabs (numeratorOf u)) (denominatorOf u) D (a + (b+b+f)) := by
  have size := product hd count count
  ipra_rw [one_mul one] at size using [subst_under]
  exact under_multiply hd scalar (under_multiply hd (under_count size) piece)

theorem multiplier_of_pieces
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hc : Γ ⊢[PRAAx] positive c) (ht : Γ ⊢[PRAAx] positive t)
    (parts : Γ ⊢[PRAAx] pieceBounds h w E s m x N G H t)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (pairing G V (assembly c G H h w E s m x) m k) k))
    (hd : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le one A)
    (scalar : Γ ⊢[PRAAx] under (zabs (numeratorOf c)) (denominatorOf c) D a)
    (count : Γ ⊢[PRAAx] under N one D b)
    (piece : Γ ⊢[PRAAx] under (zabs (numeratorOf t)) (denominatorOf t) D f)
    (correction : Γ ⊢[PRAAx] under (zabs (numeratorOf R)) (denominatorOf R) D g)
    (fit : Γ ⊢[PRAAx] zle
      (ZT.ofNat A*(ZT.ofNat k*(a + (b+b+f) + g)) + ZT.ofNat D*(price+ZT.ofNat one))
      (ZT.ofNat zero)) :
    let Z := normalize (ZT.ofNat (bottom A price)) (top A price)
    let y := multiplier G V (assembly c G H h w E s m x) m k R
    Γ ⊢[PRAAx] nonzero y ⋏ bounded (embed (divide y Z)) one one := by
  have hn := count.andE₁.andE₁
  have pos := positive_mul hc (positive_mul (positive_natCode_of_pos (Common.one_le_mul _ _ hn hn)) ht)
  exact multiplier_bound_of_rates hd ha gs gp nz pos
    (assembly_bound c gs gp hs hp (positive_nonneg ht) parts) (cap_rate hd scalar count piece)
      correction fit

#print axioms under_count
#print axioms cap_rate
#print axioms multiplier_of_pieces

end LeanProofs.IPRA.Analysis.RationalRowProducts
