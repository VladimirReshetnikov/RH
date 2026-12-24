import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPathGrowth
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPathIteration

/-! # The inverse and height invariants along the whole descent

After t jumps the state still represents a unit, and its associated
column has grown by at most the t-th power of the one-step factor. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra
set_option maxHeartbeats 1000000
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect subst_integerRect)
open RationalIntegralRepresentation (factor subst_norm)
open RationalOrthogonalBasis (vecZero subst_vecZero)
open RationalColumnHeight (height subst_height)
open RationalColumnKey (subst_transition)
open RationalIntegralRepresentation (subst_inversePair subst_orbit)
open RationalStarAlgebraTraceForm (subst_algMul subst_regRep)
open RationalBlockAlgebraDeterminant (subst_isRatField)
open RationalDeterminantFamily (subst_boundedEntries)
open RationalIntegralBlocks (subst_integerBasis)
open RationalIntegralRepresentation (inverse_identity)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G d e i : PTm n} {E D a z t I : PTm n}

theorem iterate (t I : PTm n) (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (ia : Γ ⊢[PRAAx] integerRect a d one) (hd : Γ ⊢[PRAAx] le one d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (live : Γ ⊢[PRAAx] neg (vecZero e d)) :
    Γ ⊢[PRAAx] valid E e d (state E e d D a t I) ⋏
      le (size E e d a (state E e d D a t I) (position E e d D a t I))
        (pw (growth d D e) t * size E e d a (pairT e e) I) := by
  ipra_binduct t using [subst_valid,subst_size,subst_state,subst_position,subst_growth,subst_pairT,pw,subst_ap2]
  · ipra_rw [state_zero,position_zero,pw_zero,one_mul] using [subst_valid,subst_size]
    refine .andI ?_ (le_refl _)
    unfold valid
    ipra_rw [fst_pair,snd_pair] using [subst_inversePair]
    exact inverse_identity field.andE₁ ie
  · ipra_step [ih] with [field,base,cap,ia,hd,ie,live] using
      [subst_isRatField,subst_integerBasis,subst_boundedEntries,subst_integerRect,neg,subst_vecZero,
       subst_valid,subst_size,subst_state,subst_position,subst_growth,subst_pairT,pw,subst_ap2]
    ipra_rw [state_succ,position_succ,pw_succ] using [subst_valid,subst_size]
    have h := growth_step (position (Syn.shift E) (Syn.shift e) (Syn.shift d) (Syn.shift D)
      (Syn.shift a) (var 0) (Syn.shift I)) field base cap ia hd ie live ih.andE₁
    exact .andI h.andE₁ (le_trans h.andE₂
      (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left _ ih.andE₂)))

#print axioms iterate

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum
