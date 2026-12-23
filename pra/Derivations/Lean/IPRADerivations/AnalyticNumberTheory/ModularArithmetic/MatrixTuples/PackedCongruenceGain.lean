import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedReduction

/-! # Extra precision from a divisible left factor

If A is zero modulo m and B and C agree modulo p, then AB and AC
agree modulo m p. The statement holds for rectangular matrices over
any positive common multiple of m p. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (coef_congr coef_zero_word)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q m p r t s A B C i j : PTm n}

theorem changeBase_eq (Q p r s : PTm n) (e : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] changeBase Q p r s A ≐ changeBase Q p r s B := by
  ipra_rw [e] using [subst_changeBase]

theorem changeBase_self (hp : Γ ⊢[PRAAx] le one p) (ha : Γ ⊢[PRAAx] lt A (size p r s)) :
    Γ ⊢[PRAAx] changeBase p p r s A ≐ A := by
  refine ext hp (changeBase_lt _ _ _ _ hp) ha ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp] using [subst_changeBase,subst_entry]
  exact (changeBase_at _ _ hp hi hj).eqTrans
    (rem_of_lt (Common.pos_of_one_le hp) (entry_lt _ _ _ _ hp))

theorem changeBase_unit (s : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q) :
    Γ ⊢[PRAAx] changeBase Q p s s (unit Q s) ≐ unit p s := by
  have h := le_trans Common.one_le_two hp
  refine ext h (changeBase_lt _ _ _ _ h) (unit_lt _ h) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,hQ,h] using [subst_changeBase,subst_unit,subst_entry]
  exact (changeBase_at _ _ h hi hj).eqTrans ((rem_of_eq (unit_at hQ hi hj)).eqTrans
    ((rem_of_lt (Common.pos_of_two_le hp) (lt_of_le_of_lt (Common.eqb_le_one _ _) hp)).eqTrans
      (unit_at hp hi hj).eqSymm))

theorem entry_dvd_of_changeBase_zero (hp : Γ ⊢[PRAAx] le one p)
    (z : Γ ⊢[PRAAx] changeBase Q p r s A ≐ zero)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] dvd p (entry Q r A i j) :=
  (changeBase_at Q A hp hi hj).eqSymm.eqTrans
    ((coef_congr (.eqRefl _) z (.eqRefl _)).eqTrans (coef_zero_word hp _))

theorem entry_rem_of_changeBase_eq (hp : Γ ⊢[PRAAx] le one p)
    (e : Γ ⊢[PRAAx] changeBase Q p r s A ≐ changeBase Q p r s B)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] rem (entry Q r A i j) p ≐ rem (entry Q r B i j) p :=
  (changeBase_at Q A hp hi hj).eqSymm.eqTrans
    ((coef_congr (.eqRefl _) e (.eqRefl _)).eqTrans (changeBase_at Q B hp hi hj))

private theorem factor_gain {x y z : PTm n} (a : Γ ⊢[PRAAx] dvd m x)
    (e : Γ ⊢[PRAAx] rem y p ≐ rem z p) :
    Γ ⊢[PRAAx] rem (x*y) (m*p) ≐ rem (x*z) (m*p) := by
  have scale (u : PTm n) := (rem_of_eq ((congrMul (factor_of_dvd a) (.eqRefl u)).eqTrans
    (IPRA.mul_assoc _ _ _))).eqTrans (Division.rem_scale m (quo x m * u) p)
  exact (scale y).eqTrans
    ((congrMul (.eqRefl m) (Division.rem_mul_congr_all (.eqRefl _) e)).eqTrans (scale z).eqSymm)

private theorem dot_gain (hm : Γ ⊢[PRAAx] le one m) (hp : Γ ⊢[PRAAx] le one p)
    (a : Γ ⊢[PRAAx] changeBase Q m r t A ≐ zero)
    (e : Γ ⊢[PRAAx] changeBase Q p t s B ≐ changeBase Q p t s C)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] rem (dot Q r t A B i j) (m*p) ≐ rem (dot Q r t A C i j) (m*p) := by
  unfold dot
  have pos := Common.pos_of_one_le (Common.one_le_mul _ _ hm hp)
  refine Foundations.ChineseRemainder.rem_sum_congr factor factor pos ?_
  ipra_enter [hl] with [hm,hp,a,e,hi,hj] using [subst_args,subst_changeBase]
  refine (rem_of_eq (factor_at _ _ _ _ _ _ _ _)).eqTrans
    (Prf.eqTrans ?_ (rem_of_eq (factor_at _ _ _ _ _ _ _ _)).eqSymm)
  exact factor_gain (entry_dvd_of_changeBase_zero hm a hi hl) (entry_rem_of_changeBase_eq hp e hl hj)

theorem changeBase_mul_gain (hm : Γ ⊢[PRAAx] le one m) (hp : Γ ⊢[PRAAx] le one p)
    (hQ : Γ ⊢[PRAAx] le one Q) (div : Γ ⊢[PRAAx] dvd (m*p) Q)
    (a : Γ ⊢[PRAAx] changeBase Q m r t A ≐ zero)
    (e : Γ ⊢[PRAAx] changeBase Q p t s B ≐ changeBase Q p t s C) :
    Γ ⊢[PRAAx] changeBase Q (m*p) r s (mul Q r t s A B) ≐
      changeBase Q (m*p) r s (mul Q r t s A C) := by
  have h := Common.one_le_mul _ _ hm hp
  refine ext h (changeBase_lt _ _ _ _ h) (changeBase_lt _ _ _ _ h) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hm,hp,hQ,h,div,a,e] using [subst_changeBase,subst_entry,subst_mul,dvd]
  refine (changeBase_at _ _ h hi hj).eqTrans (Prf.eqTrans ?_ (changeBase_at _ _ h hi hj).eqSymm)
  exact ((rem_of_eq (mul_at _ _ _ hQ hi hj)).eqTrans (rem_rem_of_dvd div)).eqTrans
    ((dot_gain hm hp a e hi hj).eqTrans
      ((rem_of_eq (mul_at _ _ _ hQ hi hj)).eqTrans (rem_rem_of_dvd div)).eqSymm)

#print axioms changeBase_eq
#print axioms changeBase_self
#print axioms changeBase_unit
#print axioms entry_dvd_of_changeBase_zero
#print axioms entry_rem_of_changeBase_eq
#print axioms changeBase_mul_gain

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
