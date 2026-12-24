import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPathShort
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPathEstimates

/-! # Choose the path length and bound its last image

The scale covers the height of the short competitor and the height
of the seed image. At the square of this scale the chosen column
has an image whose d-th power of height is at most |det G|. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra
open LeanProofs.IPRA.Foundations.RangeMaximum (maxT subst_maxT le_maxT_l le_maxT_r)
open RationalColumnHeight (height height_pos subst_height)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matMul subst_matMul)
open RationalOrthogonalBasis (vecZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G d e i : PTm n}

def span (G d e : PTm n) :=
  maxT one (maxT (height (competitor G d) d) (height (matMul G e d d one) d))

def finish (G d e : PTm n) := span G d e * span G d e

ipra_subst span [subst_maxT,subst_height,subst_competitor,subst_matMul]
ipra_subst finish [subst_span]

theorem span_pos (G d e : PTm n) : Γ ⊢[PRAAx] le one (span G d e) :=
  le_maxT_l _ _

theorem finish_pos (G d e : PTm n) : Γ ⊢[PRAAx] le one (finish G d e) :=
  Common.one_le_mul _ _ (span_pos G d e) (span_pos G d e)

theorem seed_bound (G : PTm n) (live : Γ ⊢[PRAAx] neg (vecZero e d)) :
    Γ ⊢[PRAAx] le (height (matMul G e d d one) d) (span G d e * height e d) := by
  have low : Γ ⊢[PRAAx] le (height (matMul G e d d one) d) (span G d e) :=
    le_trans (le_maxT_r _ _) (le_maxT_r _ _)
  exact le_trans low (le_congr (Common.mul_one_right _) (.eqRefl _)
    (mul_le_mul_left _ (height_pos live)))

theorem last_power (ig : Γ ⊢[PRAAx] integerMatrix G d)
    (nz : Γ ⊢[PRAAx] le one (weight G d)) (hd : Γ ⊢[PRAAx] le one d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (live : Γ ⊢[PRAAx] neg (vecZero e d)) :
    let X := pick G d (span G d e) (finish G d e) e
    Γ ⊢[PRAAx] le (pw (height (matMul G X d d one) d) d) (weight G d) := by
  ipra_rcases short_image ig nz hd as ⟨iy,ny,nv,bound⟩
  have small : Γ ⊢[PRAAx] le (height (competitor G d) d) (span G d e) :=
    le_trans (le_maxT_l _ _) (le_maxT_r _ _)
  have h := pick_last ig (span_pos G d e) ie live (height_pos nv) iy ny small (le_refl _)
  exact le_trans (pw_le_pw d h) bound

#print axioms subst_span
#print axioms subst_finish
#print axioms span_pos
#print axioms finish_pos
#print axioms seed_bound
#print axioms last_power

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum
