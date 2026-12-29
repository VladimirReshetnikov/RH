import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameProjection
import IPRADerivations.Core.Permutation
import IPRADerivations.Core.Chain

/-! # Translating two product tests by a pair of units

If PX = YP then multiplying Z on the left by X carries the two
tests PZ = P and ZR = R to equality with the index of X. The
opposite relation XR = RY gives the corresponding result for Y.
The modulus need not be prime. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


variable {n : ℕ} {Γ : List (Fm PTm n)}
  {q m P R X Y L K A B : PTm n}

def sourceIndex (q m P R X : PTm n) :=
  pairT (mul q m m m P X) (mul q m m m X R)

def targetIndex (q m P R Y : PTm n) :=
  pairT (mul q m m m Y P) (mul q m m m R Y)

ipra_subst sourceIndex [subst_pairT,subst_mul]
ipra_subst targetIndex [subst_pairT,subst_mul]

theorem left_pair_eqb (hq : Γ ⊢[PRAAx] le two q)
    (fy : Γ ⊢[PRAAx] mul q m m m K Y ≐ unit q m)
    (fx : Γ ⊢[PRAAx] mul q m m m L X ≐ unit q m)
    (ha : Γ ⊢[PRAAx] lt A (size q m m)) (hb : Γ ⊢[PRAAx] lt B (size q m m))
    (hp : Γ ⊢[PRAAx] lt P (size q m m)) (hr : Γ ⊢[PRAAx] lt R (size q m m)) :
    Γ ⊢[PRAAx] eqb (pairT (mul q m m m Y A) (mul q m m m X B))
        (pairT (mul q m m m Y P) (mul q m m m X R)) ≐
      eqb (pairT A B) (pairT P R) := by
  refine Permutation.eqb_swap ?_ ?_
  · ipra_enter [miss,hit]
    exact miss.impE (congrPairT (mul_eq _ _ _ _ (.eqRefl _) ((fst_pair _ _).eqSymm.eqTrans hit.fstE))
      (mul_eq _ _ _ _ (.eqRefl _) ((snd_pair _ _).eqSymm.eqTrans hit.sndE)))
  ipra_enter [hit] with [hq,fy,fx,ha,hb,hp,hr]
  exact congrPairT (frame_cancel hq fy ha hp ((fst_pair _ _).eqSymm.eqTrans hit.fstE))
    (frame_cancel hq fx hb hr ((snd_pair _ _).eqSymm.eqTrans hit.sndE))

theorem sourceIndex_translate (Z : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] lt P (size q m m)) (hr : Γ ⊢[PRAAx] lt R (size q m m))
    (fx : Γ ⊢[PRAAx] mul q m m m L X ≐ unit q m)
    (fy : Γ ⊢[PRAAx] mul q m m m K Y ≐ unit q m)
    (f : Γ ⊢[PRAAx] mul q m m m P X ≐ mul q m m m Y P) :
    Γ ⊢[PRAAx] eqb (sourceIndex q m P R (mul q m m m X Z)) (sourceIndex q m P R X) ≐
      eqb (sourceIndex q m P R Z) (pairT P R) := by
  have h := le_trans Common.one_le_two hq
  have l := ipra_chain [← mul_assoc m m m m P X Z h, mul_eq q m m m f (.eqRefl Z),
    mul_assoc m m m m Y P Z h]
  refine (Common.congrEqb (congrPairT l (mul_assoc m m m m X Z R h))
    (congrPairT f (.eqRefl _))).eqTrans ?_
  exact left_pair_eqb hq fy fx (mul_lt _ _ _ _ _ h) (mul_lt _ _ _ _ _ h) hp hr

theorem targetIndex_translate (Z : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] lt P (size q m m)) (hr : Γ ⊢[PRAAx] lt R (size q m m))
    (fx : Γ ⊢[PRAAx] mul q m m m L X ≐ unit q m)
    (fy : Γ ⊢[PRAAx] mul q m m m K Y ≐ unit q m)
    (g : Γ ⊢[PRAAx] mul q m m m X R ≐ mul q m m m R Y) :
    Γ ⊢[PRAAx] eqb (targetIndex q m P R (mul q m m m Y Z)) (targetIndex q m P R Y) ≐
      eqb (targetIndex q m P R Z) (pairT P R) := by
  have h := le_trans Common.one_le_two hq
  have r := ipra_chain [← mul_assoc m m m m R Y Z h, mul_eq q m m m g.eqSymm (.eqRefl Z),
    mul_assoc m m m m X R Z h]
  refine (Common.congrEqb (congrPairT (mul_assoc m m m m Y Z P h) r)
    (congrPairT (.eqRefl _) g.eqSymm)).eqTrans ?_
  exact left_pair_eqb hq fy fx (mul_lt _ _ _ _ _ h) (mul_lt _ _ _ _ _ h) hp hr

#print axioms left_pair_eqb
#print axioms sourceIndex_translate
#print axioms targetIndex_translate

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
