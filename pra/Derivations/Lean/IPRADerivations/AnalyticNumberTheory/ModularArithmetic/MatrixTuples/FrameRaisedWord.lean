import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameRaisingResidue
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedResidualShift

/-! # The prime-dimensional obstruction at any coordinate line

Each row in the word takes value one on the same coordinate column.
A second coordinate row kills that column. In dimension at least two
we can choose one of the first two rows. No basis for the quotient
and no matrix for its action are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m i r B D R x k j d z : PTm n} {U H : PTm 2}

def raisedWord (U : PTm 2) (p m i x k : PTm n) :=
  matrixWord (residualAt U) p m (residualData p m one (basisColumn p m i one) x) k

ipra_subst raisedWord [subst_matrixWord,subst_residualData,subst_basisColumn]

theorem raisedWord_shift_ne_zero_at (a j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i m) (hr : Γ ⊢[PRAAx] lt r m) (hne : Γ ⊢[PRAAx] neg (r ≐ i))
    (steps : Γ ⊢[PRAAx] residualSteps U p m one (basisColumn p m i one) x k)
    (bv : let V := basisColumn p m i one
      Γ ⊢[PRAAx] mul p m m one B V ≐ mul p m one one V D)
    (inv : Γ ⊢[PRAAx] mul p m m m B R ≐ unit p m) :
    let C := mul p m m m (raisedWord U p m i x k) B
    Γ ⊢[PRAAx] neg (matrixPower p m (add p m m C (scalarMatrix p m a)) j ≐ zero) := by
  have u := le_trans Common.one_le_two hp.andE₁
  have nz := (split_maps_ne_zero hp.andE₁ (le_refl one) (basisColumn_retraction hp.andE₁ hr)).andE₁
  have miss : Γ ⊢[PRAAx] entry p one (coordinateRow p m r) zero i ≐ zero :=
    (transpose_at (basisColumn p m r one) u (le_refl one) hi).eqTrans (basisColumn_other u hp.andE₁ hi hne)
  exact residual_word_shift_ne_zero (F := coordinateRow p m r) (t := one) (V := basisColumn p m i one)
    j a hp (basisColumn_lt m i one u) steps
    (transpose_lt m one (basisColumn p m r one) u) nz (basisColumn_zero_of_entry hp.andE₁ hi miss) bv inv

theorem raisedWord_shift_ne_zero (a j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le two m) (hi : Γ ⊢[PRAAx] lt i m)
    (steps : Γ ⊢[PRAAx] residualSteps U p m one (basisColumn p m i one) x k)
    (bv : Γ ⊢[PRAAx] mul p m m one B (basisColumn p m i one) ≐
      mul p m one one (basisColumn p m i one) D)
    (inv : Γ ⊢[PRAAx] mul p m m m B R ≐ unit p m) :
    let C := mul p m m m (raisedWord U p m i x k) B
    Γ ⊢[PRAAx] neg (matrixPower p m (add p m m C (scalarMatrix p m a)) j ≐ zero) := by
  intro C
  ipra_cases (eq_or_ne i zero) as [z,nz] with [hp,hm,hi,steps,bv,inv]
  · have e : _ ⊢[PRAAx] lt i one := le_congr (congrSucc z).eqSymm (.eqRefl _) (le_refl one)
    exact raisedWord_shift_ne_zero_at (r := one) a j hp hi hm (Order.ne_symm (Common.ne_of_lt e)) steps bv inv
  · exact raisedWord_shift_ne_zero_at (r := zero) a j hp hi (le_trans Common.one_le_two hm)
      (Order.ne_symm nz) steps bv inv

theorem raisedWord_no_power_annihilator (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] prime m) (hi : Γ ⊢[PRAAx] lt i m)
    (steps : Γ ⊢[PRAAx] residualSteps U p m one (basisColumn p m i one) x k)
    (bv : Γ ⊢[PRAAx] mul p m m one B (basisColumn p m i one) ≐
      mul p m one one (basisColumn p m i one) D)
    (inv : Γ ⊢[PRAAx] mul p m m m B R ≐ unit p m)
    (hj : Γ ⊢[PRAAx] le two j) (deg : Γ ⊢[PRAAx] m ≐ j*d)
    (lead : Γ ⊢[PRAAx] inst2 H zero z ≐ one) :
    let C := mul p m m m (raisedWord U p m i x k) B
    Γ ⊢[PRAAx] neg (matrixPower p m (horner H p m C z (succ d)) j ≐ zero) :=
  no_power_annihilator_of_shifts hp.andE₁ hm (mul_lt _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁))
    hj deg lead (raisedWord_shift_ne_zero (inst2 H one z) j hp hm.andE₁ hi steps bv inv)

#print axioms raisedWord_shift_ne_zero_at
#print axioms raisedWord_shift_ne_zero
#print axioms raisedWord_no_power_annihilator

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
