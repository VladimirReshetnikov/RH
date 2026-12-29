import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedProductIndex
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRightUnits

/-! # Right translation of the two product tests

Right translation uses the other component of the matching
equation. It carries the same identity fibre as left translation. -/

set_option autoImplicit false
set_option maxHeartbeats 975000
set_option maxRecDepth 20300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


variable {n : ℕ} {Γ : List (Fm PTm n)}
  {q m P R X Y L K A B : PTm n}

theorem right_pair_eqb (hq : Γ ⊢[PRAAx] le two q)
    (fx : Γ ⊢[PRAAx] mul q m m m X L ≐ unit q m)
    (fy : Γ ⊢[PRAAx] mul q m m m Y K ≐ unit q m)
    (ha : Γ ⊢[PRAAx] lt A (size q m m)) (hb : Γ ⊢[PRAAx] lt B (size q m m))
    (hp : Γ ⊢[PRAAx] lt P (size q m m)) (hr : Γ ⊢[PRAAx] lt R (size q m m)) :
    Γ ⊢[PRAAx] eqb (pairT (mul q m m m A X) (mul q m m m B Y))
        (pairT (mul q m m m P X) (mul q m m m R Y)) ≐
      eqb (pairT A B) (pairT P R) := by
  refine Permutation.eqb_swap ?_ ?_
  · ipra_enter [miss,hit]
    exact miss.impE (congrPairT (mul_eq _ _ _ _ ((fst_pair _ _).eqSymm.eqTrans hit.fstE) (.eqRefl _))
      (mul_eq _ _ _ _ ((snd_pair _ _).eqSymm.eqTrans hit.sndE) (.eqRefl _)))
  ipra_enter [hit] with [hq,fx,fy,ha,hb,hp,hr]
  exact congrPairT
    (Common.eq_of_eqb ((eqb_mul_right hq fx ha hp).eqSymm.eqTrans
      (eqb_of_eq ((fst_pair _ _).eqSymm.eqTrans hit.fstE))))
    (Common.eq_of_eqb ((eqb_mul_right hq fy hb hr).eqSymm.eqTrans
      (eqb_of_eq ((snd_pair _ _).eqSymm.eqTrans hit.sndE))))

theorem sourceIndex_right (Z : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] lt P (size q m m)) (hr : Γ ⊢[PRAAx] lt R (size q m m))
    (fx : Γ ⊢[PRAAx] mul q m m m X L ≐ unit q m)
    (fy : Γ ⊢[PRAAx] mul q m m m Y K ≐ unit q m)
    (g : Γ ⊢[PRAAx] mul q m m m X R ≐ mul q m m m R Y) :
    Γ ⊢[PRAAx] eqb (sourceIndex q m P R (mul q m m m Z X)) (sourceIndex q m P R X) ≐
      eqb (sourceIndex q m P R Z) (pairT P R) := by
  have h := le_trans Common.one_le_two hq
  have r := ipra_chain [mul_assoc m m m m Z X R h, mul_eq q m m m (.eqRefl Z) g,
    ← mul_assoc m m m m Z R Y h]
  refine (Common.congrEqb (congrPairT (mul_assoc m m m m P Z X h).eqSymm r)
    (congrPairT (.eqRefl _) g)).eqTrans ?_
  exact right_pair_eqb hq fx fy (mul_lt _ _ _ _ _ h) (mul_lt _ _ _ _ _ h) hp hr

theorem targetIndex_right (Z : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] lt P (size q m m)) (hr : Γ ⊢[PRAAx] lt R (size q m m))
    (fx : Γ ⊢[PRAAx] mul q m m m X L ≐ unit q m)
    (fy : Γ ⊢[PRAAx] mul q m m m Y K ≐ unit q m)
    (f : Γ ⊢[PRAAx] mul q m m m P X ≐ mul q m m m Y P) :
    Γ ⊢[PRAAx] eqb (targetIndex q m P R (mul q m m m Z Y)) (targetIndex q m P R Y) ≐
      eqb (targetIndex q m P R Z) (pairT P R) := by
  have h := le_trans Common.one_le_two hq
  have l := ipra_chain [mul_assoc m m m m Z Y P h, mul_eq q m m m (.eqRefl Z) f.eqSymm,
    ← mul_assoc m m m m Z P X h]
  refine (Common.congrEqb (congrPairT l (mul_assoc m m m m R Z Y h).eqSymm)
    (congrPairT f.eqSymm (.eqRefl _))).eqTrans ?_
  exact right_pair_eqb hq fx fy (mul_lt _ _ _ _ _ h) (mul_lt _ _ _ _ _ h) hp hr

#print axioms right_pair_eqb
#print axioms sourceIndex_right
#print axioms targetIndex_right

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
