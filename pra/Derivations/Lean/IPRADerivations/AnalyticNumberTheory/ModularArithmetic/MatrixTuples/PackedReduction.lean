import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedUnits
import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.Core.OffsetOrder

/-! # Repacking a residue matrix at a different modulus

A larger modulus gives a canonical section, using the least residue of
each entry. Reduction to a factor commutes with matrix multiplication. -/

set_option autoImplicit false
set_option maxHeartbeats 820000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p Q m l k i j A : PTm n}

private def oldEntry : PTm 3 :=
  entry (fstT (var 2)) (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 1) (var 0)

def changeBase (Q p m k A : PTm n) := pack oldEntry p m k (pairT Q (pairT m A))

ipra_subst changeBase [subst_pack]

theorem changeBase_lt (Q m k A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (changeBase Q p m k A) (size p m k) :=
  pack_lt _ _ _ _ hp

theorem changeBase_at (Q A : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] entry p m (changeBase Q p m k A) i j ≐ rem (entry Q m A i j) p := by
  refine (pack_at _ _ hp hi hj).eqTrans (congrAp2 remF ?_ (.eqRefl _))
  ipra_eval [oldEntry,subst_entry]

theorem changeBase_zero (m k : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] changeBase Q p m k zero ≐ zero := by
  refine ext hp (changeBase_lt _ _ _ _ hp) (zero_lt _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,hQ] using [subst_changeBase,subst_entry]
  exact (changeBase_at _ _ hp hi hj).eqTrans ((rem_of_eq (GRH.coef_zero_word hQ _)).eqTrans
    ((rem_zero _).eqTrans (GRH.coef_zero_word hp _).eqSymm))

theorem changeBase_one (Q m k A : PTm n) : Γ ⊢[PRAAx] changeBase Q one m k A ≐ zero := by
  refine ext (le_refl one) (changeBase_lt _ _ _ _ (le_refl _)) (zero_lt _ _ (le_refl _)) ?_
  unfold agree sameColumn
  ipra_enter [_hj,_hi] using [subst_changeBase,subst_entry]
  exact (Order.eq_zero_of_lt_one (entry_lt _ _ _ _ (le_refl _))).eqTrans
    (GRH.coef_zero_word (le_refl one) _).eqSymm

theorem changeBase_section (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] le p Q)
    (ha : Γ ⊢[PRAAx] lt A (size p m k)) :
    Γ ⊢[PRAAx] changeBase Q p m k (changeBase p Q m k A) ≐ A := by
  refine ext hp (changeBase_lt _ _ _ _ hp) ha ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,h] using [subst_changeBase,subst_entry]
  have hQ := le_trans hp h
  exact (changeBase_at _ _ hp hi hj).eqTrans
    ((rem_of_eq ((changeBase_at _ _ hQ hi hj).eqTrans
      (rem_of_lt (Common.pos_of_one_le hQ) (lt_of_lt_of_le (entry_lt _ _ _ _ hp) h)))).eqTrans
        (rem_of_lt (Common.pos_of_one_le hp) (entry_lt _ _ _ _ hp)))

theorem changeBase_comp (M m k A : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hQ : Γ ⊢[PRAAx] le one Q) (h : Γ ⊢[PRAAx] dvd p Q) :
    Γ ⊢[PRAAx] changeBase Q p m k (changeBase M Q m k A) ≐ changeBase M p m k A := by
  refine ext hp (changeBase_lt _ _ _ _ hp) (changeBase_lt _ _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,hQ,h] using [subst_changeBase,subst_entry,dvd]
  exact (changeBase_at _ _ hp hi hj).eqTrans ((rem_of_eq (changeBase_at _ _ hQ hi hj)).eqTrans
    ((Division.rem_rem_of_factor (factor_of_dvd h)).eqTrans (changeBase_at _ _ hp hi hj).eqSymm))

private theorem changeBase_residue (Q A : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] rem (entry Q m A i j) p ≐ rem (entry p m (changeBase Q p m k A) i j) p :=
  ((rem_of_eq (changeBase_at Q A hp hi hj)).eqTrans
    (Division.rem_idempotent (Common.pos_of_one_le hp))).eqSymm

private theorem changeBase_dot (Q l A B : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] rem (dot Q m l A B i j) p ≐
      rem (dot p m l (changeBase Q p m l A) (changeBase Q p l k B) i j) p := by
  unfold dot
  refine Foundations.ChineseRemainder.rem_sum_congr factor factor (Common.pos_of_one_le hp) ?_
  ipra_enter [ha] with [hp,hi,hj] using [subst_args,subst_changeBase]
  refine (rem_of_eq (factor_at _ _ _ _ _ _ _ _)).eqTrans
    (Prf.eqTrans ?_ (rem_of_eq (factor_at _ _ _ _ _ _ _ _)).eqSymm)
  exact Division.rem_mul_congr_all (changeBase_residue _ _ hp hi ha) (changeBase_residue _ _ hp ha hj)

theorem changeBase_mul (m l k A B : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hQ : Γ ⊢[PRAAx] le one Q) (h : Γ ⊢[PRAAx] dvd p Q) :
    Γ ⊢[PRAAx] changeBase Q p m k (mul Q m l k A B) ≐
      mul p m l k (changeBase Q p m l A) (changeBase Q p l k B) := by
  refine ext hp (changeBase_lt _ _ _ _ hp) (mul_lt _ _ _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,hQ,h] using [subst_changeBase,subst_entry,subst_mul,dvd]
  exact (changeBase_at _ _ hp hi hj).eqTrans ((rem_of_eq (mul_at _ _ _ hQ hi hj)).eqTrans
    ((Division.rem_rem_of_factor (factor_of_dvd h)).eqTrans
      ((changeBase_dot _ _ _ _ hp hi hj).eqTrans (mul_at _ _ _ hp hi hj).eqSymm)))

#print axioms changeBase_at
#print axioms changeBase_zero
#print axioms changeBase_one
#print axioms changeBase_section
#print axioms changeBase_comp
#print axioms changeBase_mul

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
