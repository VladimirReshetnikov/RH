import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicComposition
import IPRADerivations.DiophantineNumberTheory.ModularCertificate

/-! # Arbitrary exponents for signed cyclic shifts

Adding h negates the shift matrix. Two such changes remove a full
period, including when h is one. Products therefore admit reduction
to congruences modulo twice the dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic

open_ipra
open RationalBlockTriangular (matNeg_congr_matEq)
open RationalLocalExceptional (matMul_neg_right)
open RationalMatrixAlgebra
open private matNeg_neg from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {h i j : PTm n}

theorem shift_period (t : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] matEq (shiftMatrix h (t+h+h)) (shiftMatrix h t) h h :=
  matEq_trans (shift_wrap _ hh) (matEq_trans (matNeg_congr_matEq (shift_wrap _ hh)) (matNeg_neg _ _ _))

theorem shift_periods (q t : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] matEq (shiftMatrix h ((h+h)*q+t)) (shiftMatrix h t) h h := by
  ipra_binduct q using [subst_matEq,subst_shiftMatrix]
  · have e : Γ ⊢[PRAAx] (h+h)*zero+t ≐ t := by ipra_ring
    exact matEq_of_eq (by ipra_rw [e] using [subst_shiftMatrix])
  · ipra_step [ih] with [hh] using [subst_matEq,subst_shiftMatrix]
    ipra_scope k sh Δ
    have e : Δ ⊢[PRAAx] (sh h+sh h)*succ k+sh t ≐ (sh h+sh h)*k+sh t+sh h+sh h := by ipra_ring
    ipra_rw [e] using [subst_matEq,subst_shiftMatrix]
    exact matEq_trans (shift_period _ hh) ih

theorem shift_reduce (t : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] matEq (shiftMatrix h t) (shiftMatrix h (rem t (h+h))) h h := by
  have pos : Γ ⊢[PRAAx] le one (h+h) := by ipra_le! with [hh]
  have e := (div_mod_at (x := t) (Common.pos_of_one_le pos)).andE₁
  refine matEq_trans (matEq_of_eq ?_) (shift_periods (quo t (h+h)) (rem t (h+h)) hh)
  ipra_congr (shiftMatrix (var 0) (var 1) : PTm 2) with [.eqRefl h,e] using [subst_shiftMatrix]

theorem shift_congruence (hh : Γ ⊢[PRAAx] le one h) (e : Γ ⊢[PRAAx] rem i (h+h) ≐ rem j (h+h)) :
    Γ ⊢[PRAAx] matEq (shiftMatrix h i) (shiftMatrix h j) h h := by
  refine matEq_trans (shift_reduce _ hh) (matEq_trans (matEq_of_eq ?_) (matEq_symm (shift_reduce _ hh)))
  ipra_rw [e] using [subst_shiftMatrix]

private theorem compose_below (t : PTm n) (hi : Γ ⊢[PRAAx] lt i (h+h)) :
    Γ ⊢[PRAAx] matEq (matMul (shiftMatrix h t) (shiftMatrix h i) h h h) (shiftMatrix h (t+i)) h h := by
  ipra_rcases lt_or_le i h as low | high with [hi]
  · exact shift_product t low
  have e := split_high high hi
  have hh : le h i :: Γ ⊢[PRAAx] le one h := by ipra_le! with [e.andE₂]
  ipra_rw [e.andE₁,← add_assoc t (monus i h) h] using [subst_matEq,subst_matMul,subst_shiftMatrix]
  exact matEq_trans (matMul_congr_right _ _ _ _ (shift_wrap _ hh))
    (matEq_trans (matMul_neg_right _ _ _ _ _) (matEq_trans
      (matNeg_congr_matEq (shift_product t e.andE₂)) (matEq_symm (shift_wrap _ hh))))

theorem shift_compose (t i : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] matEq (matMul (shiftMatrix h t) (shiftMatrix h i) h h h) (shiftMatrix h (t+i)) h h := by
  have pos := Common.pos_of_one_le (show Γ ⊢[PRAAx] le one (h+h) by ipra_le! with [hh])
  have bound := (div_mod_at (x := i) pos).andE₂
  refine matEq_trans (matMul_congr_right _ _ _ _ (shift_reduce i hh))
    (matEq_trans (compose_below _ bound) (shift_congruence hh ?_))
  exact DiophantineNumberTheory.ModularCertificate.rem_add_congr pos (.eqRefl _) (Division.rem_idempotent pos)

#print axioms shift_reduce
#print axioms shift_congruence
#print axioms shift_compose

end LeanProofs.IPRA.Analysis.RationalNegacyclic
