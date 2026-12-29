import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameRaisedWord
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHornerAlgebra

/-! # Primitive scalar combinations of a raised word

A unit leading coefficient can be absorbed in the closing matrix.
A unit constant coefficient acts invertibly on the distinguished line,
even when the leading coefficient vanishes at the chosen prime. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.DivisionBounds (rem_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m i r s B D R x k : PTm n} {U : PTm 2}

theorem scalarMatrix_inverse (m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] le one (rem r p)) :
    Γ ⊢[PRAAx] mul p m m m (scalarMatrix p m r)
      (scalarMatrix p m (PowerResidue.res (rem r p) p one)) ≐ unit p m := by
  have e := prime_inverse_of_lt hp hr (rem_lt r p (le_trans Common.one_le_two hp.andE₁))
  let a := PowerResidue.res (rem r p) p one
  exact ipra_chain [mul_eq p m m m (scalarMatrix_rem m r hp.andE₁) (.eqRefl (scalarMatrix p m a)),
    ← scalarMatrix_mul (rem r p) a hp.andE₁,
    scalarMatrix_congr m hp.andE₁ (e.eqTrans (Euler.rem_small hp.andE₁ hp.andE₁).eqSymm),
    scalarMatrix_one m hp.andE₁]

theorem raisedWord_primitive_shift_ne_zero (j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le two m) (hi : Γ ⊢[PRAAx] lt i m)
    (steps : Γ ⊢[PRAAx] residualSteps U p m one (basisColumn p m i one) x k)
    (bv : Γ ⊢[PRAAx] mul p m m one B (basisColumn p m i one) ≐
      mul p m one one (basisColumn p m i one) D)
    (inv : Γ ⊢[PRAAx] mul p m m m B R ≐ unit p m)
    (prim : Γ ⊢[PRAAx] le one (rem r p) ⋎ le one (rem s p)) :
    let C := mul p m m m (raisedWord U p m i x k) B
    Γ ⊢[PRAAx] neg (matrixPower p m
      (add p m m (mul p m m m (scalarMatrix p m r) C) (scalarMatrix p m s)) j ≐ zero) := by
  intro C
  let V := basisColumn p m i one
  let S := scalarMatrix p m r
  let W := raisedWord U p m i x k
  change Γ ⊢[PRAAx] neg (matrixPower p m (add p m m (mul p m m m S C) (scalarMatrix p m s)) j ≐ zero)
  have u := le_trans Common.one_le_two hp.andE₁
  ipra_cases prim as [hr,hs] with [hp,hm,hi,steps,bv,inv,u]
  · let T := scalarMatrix p m (PowerResidue.res (rem r p) p one)
    have close : _ ⊢[PRAAx] mul p m m m (mul p m m m S B) (mul p m m m R T) ≐ unit p m :=
      ipra_chain [mul_assoc m m m m S B (mul p m m m R T) u,
        mul_eq _ _ _ _ (.eqRefl S) (left_restore hp.andE₁ inv
          (scalarMatrix_lt m (PowerResidue.res (rem r p) p one) u)),
        scalarMatrix_inverse m hp hr]
    have line : _ ⊢[PRAAx] mul p m m one (mul p m m m S B) V ≐
        mul p m one one V (mul p one one one (scalarMatrix p one r) D) :=
      ipra_chain [mul_assoc m m m one S B V u,mul_eq _ _ _ _ (.eqRefl S) bv,
        ← mul_assoc _ _ _ _ _ _ _ u,
        mul_eq _ _ _ _ (scalarMatrix_slide_any r hp.andE₁) (.eqRefl D),
        mul_assoc _ _ _ _ _ _ _ u]
    have e : _ ⊢[PRAAx] mul p m m m S C ≐
        mul p m m m (raisedWord U p m i x k) (mul p m m m S B) :=
      ipra_chain [← mul_assoc m m m m S W B u,
        mul_eq _ _ _ _ (scalarMatrix_slide_any r hp.andE₁) (.eqRefl B),
        mul_assoc _ _ _ _ _ _ _ u]
    ipra_rw [e] using [subst_matrixPower,subst_add]
    exact raisedWord_shift_ne_zero s j hp hm hi steps line close
  · have hv := basisColumn_lt m i one u
    have lv := residualSteps_at steps (le_refl k)
    have nz := (split_maps_ne_zero hp.andE₁ (le_refl one) lv).andE₂
    have kill : _ ⊢[PRAAx] mul p m m one (raisedWord U p m i x k) V ≐ zero :=
      (mul_eq _ _ _ _ (residual_word hp.andE₁ hv steps) (.eqRefl V)).eqTrans
        (residual_kills hp.andE₁ hv lv)
    have scaled : _ ⊢[PRAAx] mul p m m one (mul p m m m S C) V ≐ zero :=
      ipra_chain [mul_assoc m m m one S C V u,
        mul_eq _ _ _ _ (.eqRefl S) (mul_kills_of_intertwine u kill bv),mul_zero _ _ _ _ u]
    exact matrixPower_ne_zero_of_subspace j hp.andE₁ hv nz (scalar_line_action hp.andE₁ scaled)
      (scalarMatrix_inverse one hp hs)

#print axioms scalarMatrix_inverse
#print axioms raisedWord_primitive_shift_ne_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
