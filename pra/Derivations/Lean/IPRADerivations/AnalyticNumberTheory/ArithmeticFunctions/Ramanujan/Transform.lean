import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.DivisorGram
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.ResidueMask
import IPRADerivations.Foundations.SignedGram

/-! # Ramanujan sums and the coprime residue mask as signed column sums -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra exports
open CoprimeMask (divisorBody divisor_at)
open LeanProofs.IPRA.Foundations.NaturalGram (row_at)
open LeanProofs.IPRA.Foundations.SignedGram (square square_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P : PTm n}

/-- The signed arithmetic sum as a body in the frequency and modulus. -/
def samples : ZB := ⟨part true (var 1) (var 0),part false (var 1) (var 0)⟩

theorem samples_at (P i : PTm n) : samples.val i P = signed P i := by
  simp only [samples,ZB.val,signed,inst2,subst_part,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

def rows (dual : Bool) : ZB := ⟨oB (matrix dual true),oB (matrix dual false)⟩

theorem ordinary_row (side : Bool) (u P : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (matrix false side)) u (pairT (succ P) P) ≐
      ap2 (sumF (divisorBody (mobius side))) (succ P) (pairT P u) := by
  refine (oB_at _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [_hd]
  refine (row_at _ _ _ _).eqTrans ?_
  rw [matrix_at]
  exact (divisor_at _ _ _ _).eqSymm

theorem dual_row (side : Bool) (u P : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (matrix true side)) u (pairT (succ P) P) ≐ part side P u := by
  unfold part
  refine (oB_at _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [_hd]
  refine (row_at _ _ _ _).eqTrans ?_
  rw [matrix_at]
  refine Prf.eqTrans ?_ (part_at _ _ _ _).eqSymm
  simp only [weight,period,if_true,contribution,amount]
  exact mul_assoc _ _ _

theorem ordinary_value (u : PTm n) (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] ZT.eq ((rows false).val u (pairT (succ P) P)) ((ZB.ofNat Totient.totBody).val u P) := by
  unfold ZT.eq ZB.val rows ZB.ofNat
  rw [Totient.inst2_tot,show inst2 (zero : PTm 2) u P = zero by simp [inst2]]
  refine (add_zero _).eqTrans ((ordinary_row true _ _).eqTrans ?_)
  refine (CoprimeMask.residue _ hp).eqTrans ((add_comm _ _).eqTrans ?_)
  exact congrAdd (.eqRefl _) (ordinary_row false _ _).eqSymm

theorem dual_value (P u : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((rows true).val u (pairT (succ P) P)) (samples.val u P) := by
  rw [samples_at]
  unfold ZT.eq ZB.val rows signed
  exact congrAdd (dual_row _ _ _) (dual_row _ _ _).eqSymm

private theorem mask_sq (a b : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (ZT.sq (ZT.ofNat (eqb a b))) (ZT.ofNat (eqb a b)) := by
  ipra_cases (Common.eqb_zero_or_one a b) as [z,o]
  · apply ZT.derive
    rw [ZT.toZ_sq,ZT.toZ_ofNat,natEq z]
    simp
  · apply ZT.derive
    rw [ZT.toZ_sq,ZT.toZ_ofNat,natEq o]
    simp

theorem mask_norm (P : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((square (ZB.ofNat Totient.totBody)).sum P P) (ZT.ofNat (Totient.phi P)) := by
  apply ZT.derive
  rw [ZT.toZ_ofNat,← ZB.toZ_sum_ofNat Totient.totBody]
  refine ZB.toZ_sum_congr _ _ _ _ _ ?_
  ipra_enter [_hi]
  rw [square_at]
  unfold ZB.val ZB.ofNat
  rw [Totient.inst2_tot,show ∀ i y : PTm (n+1), inst2 (zero : PTm 2) i y = zero by simp [inst2]]
  exact mask_sq _ _

#print axioms ordinary_value
#print axioms dual_value
#print axioms mask_norm

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
