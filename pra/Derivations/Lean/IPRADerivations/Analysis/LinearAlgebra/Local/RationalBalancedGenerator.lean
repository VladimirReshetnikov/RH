import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPathInduction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitNorm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedPair

/-! # A balanced associate by bounded search

For a nonzero integral column a in a field, construct integral
inverse multipliers u and w such that the height of a u to the
d-th power is at most C^d times its absolute norm. The constant
C depends only on the dimension, structure bound and identity. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra
set_option maxHeartbeats 1200000
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect subst_integerRect integer_regular)
open RationalIntegralRepresentation (norm subst_norm)
open RationalOrthogonalBasis (vecZero subst_vecZero)
open RationalStarAlgebraTraceForm (regRep)
open RationalColumnHeight (height subst_height)
open RationalColumnKey (subst_transition)
open RationalIntegralRepresentation (inversePair subst_inversePair subst_orbit)
open RationalStarAlgebraTraceForm (algMul subst_algMul subst_regRep)
open RationalIntegralRepresentation (orbit_start_height orbit_end_height integer_product
  associate_nonzero norm_associate norm_nonzero balanced)
open RationalPositiveDefiniteEquivalence (vecZero_congr_matEq)
open RationalStarAlgebraTraceForm (algCoords_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G d e i : PTm n} {E D a z t I : PTm n}

def balanceBound (d D e : PTm n) := pw (growth d D e) (limit d D)

def witnesses (E e d D a : PTm n) :=
  state E e d D a (limit d D) (finish (regRep E d a) d e)

ipra_subst balanceBound [subst_growth,subst_limit]
ipra_subst witnesses [subst_state,subst_limit,subst_finish,subst_regRep]

theorem compressed_height (I : PTm n) (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (ia : Γ ⊢[PRAAx] integerRect a d one) (hd : Γ ⊢[PRAAx] le one d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (live : Γ ⊢[PRAAx] neg (vecZero e d)) :
    let z := state E e d D a (limit d D) I
    let X := column (regRep E d a) d e I
    Γ ⊢[PRAAx] valid E e d z ⋏ le (height (algMul E d a (fstT z)) d)
      (balanceBound d D e * height (algMul E d a X) d) := by
  intro z X
  have h := iterate (limit d D) I field base cap ia hd ie live
  have stop : Γ ⊢[PRAAx] position E e d D a (limit d D) I ≐ zero :=
    reaches_seed I field base cap ia hd ie live
  have last : Γ ⊢[PRAAx] size E e d a z (position E e d D a (limit d D) I) ≐
      height (algMul E d a (fstT z)) d := by
    unfold size
    ipra_rw [stop,column_zero] using [subst_column,subst_height,subst_orbit]
    exact orbit_end_height field.andE₁ base ie ia h.andE₁.andE₁
  have first : Γ ⊢[PRAAx] size E e d a (pairT e e) I ≐ height (algMul E d a X) d := by
    unfold size
    ipra_rw [fst_pair] using [subst_height,subst_orbit]
    exact orbit_start_height field.andE₁ base ie ia
      (column_spec I (integer_regular base ia) ie live).andE₁
  exact .andI h.andE₁ (le_congr last (congrMul (.eqRefl _) first) h.andE₂)

theorem balanced_generator (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (ia : Γ ⊢[PRAAx] integerRect a d one) (hd : Γ ⊢[PRAAx] le one d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (nz : Γ ⊢[PRAAx] neg (vecZero a d)) :
    let z := witnesses E e d D a
    let u := fstT z
    let w := sndT z
    let b := algMul E d a u
    Γ ⊢[PRAAx] inversePair E e d u w ⋏ integerRect b d one ⋏ neg (vecZero b d) ⋏
      (norm E d b ≐ norm E d a) ⋏ balanced E d (balanceBound d D e) b := by
  intro z u w b
  have alg := field.andE₁.andE₁
  have live : Γ ⊢[PRAAx] neg (vecZero e d) :=
    .impI (nz.wk.impE (vecZero_congr_matEq (algCoords_regRep E e d a alg.wk)
      (image_zero (regRep E d a) d Prf.hyp0)))
  have h := compressed_height (finish (regRep E d a) d e) field base cap ia hd ie live
  have inv : Γ ⊢[PRAAx] inversePair E e d u w := h.andE₁
  have eq := norm_associate alg base ie ia inv
  have small := column_last (integer_regular base ia) (norm_nonzero field nz) hd ie live
  have bound := le_trans (le_congr (.eqRefl _) (pw_mul_bases _ _ d) (pw_le_pw d h.andE₂))
    (mul_le_mul_left _ (le_congr (.eqRefl _) eq.eqSymm small))
  exact .andI inv (.andI (integer_product base ia inv.andE₁)
    (.andI (associate_nonzero alg inv nz) (.andI eq bound)))

#print axioms subst_balanceBound
#print axioms subst_witnesses
#print axioms compressed_height
#print axioms balanced_generator

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum
