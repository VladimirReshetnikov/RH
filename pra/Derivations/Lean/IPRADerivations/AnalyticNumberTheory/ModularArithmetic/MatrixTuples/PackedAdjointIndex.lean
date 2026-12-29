import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedAdjointPermutation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedProductIndex

/-! # Exchanging the two product tests by an adjoint

The adjoint reverses multiplication. If it fixes both frame matrices,
it takes the source test at the identity to the target test there.
Injectivity on bounded codes suffices for this comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {q m J H P R A B : PTm n}

theorem adjoint_eq (q m J H : PTm n) (e : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] adjoint q m J H A ≐ adjoint q m J H B := by
  ipra_rw [e] using [subst_adjoint]

theorem adjoint_injective (hq : Γ ⊢[PRAAx] le two q)
    (b : Γ ⊢[PRAAx] basisChange q m J H)
    (ha : Γ ⊢[PRAAx] lt A (size q m m)) (hb : Γ ⊢[PRAAx] lt B (size q m m))
    (e : Γ ⊢[PRAAx] adjoint q m J H A ≐ adjoint q m J H B) :
    Γ ⊢[PRAAx] A ≐ B := by
  have h := le_trans Common.one_le_two hq
  have t := conjugate_injective hq b (transpose_lt m m A h) (transpose_lt m m B h) e
  exact ipra_chain [← transpose_transpose h ha, transpose_eq q m m t, transpose_transpose h hb]

theorem adjoint_product (A B : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (b : Γ ⊢[PRAAx] basisChange q m J H) :
    Γ ⊢[PRAAx] adjoint q m J H (mul q m m m A B) ≐
      mul q m m m (adjoint q m J H B) (adjoint q m J H A) := by
  unfold adjoint
  ipra_rw [transpose_mul m m m A B (le_trans Common.one_le_two hq)] using [subst_conjugate]
  exact conjugate_product _ _ hq b

theorem targetIndex_adjoint (X : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (b : Γ ⊢[PRAAx] basisChange q m J H)
    (fp : Γ ⊢[PRAAx] adjoint q m J H P ≐ P) (fr : Γ ⊢[PRAAx] adjoint q m J H R ≐ R) :
    Γ ⊢[PRAAx] targetIndex q m P R (adjoint q m J H X) ≐
      pairT (adjoint q m J H (mul q m m m P X)) (adjoint q m J H (mul q m m m X R)) :=
  congrPairT ((mul_eq q m m m (.eqRefl _) fp.eqSymm).eqTrans (adjoint_product P X hq b).eqSymm)
    ((mul_eq q m m m fr.eqSymm (.eqRefl _)).eqTrans (adjoint_product X R hq b).eqSymm)

theorem adjoint_pair_eqb (hq : Γ ⊢[PRAAx] le two q)
    (b : Γ ⊢[PRAAx] basisChange q m J H)
    (ha : Γ ⊢[PRAAx] lt A (size q m m)) (hb : Γ ⊢[PRAAx] lt B (size q m m))
    (hp : Γ ⊢[PRAAx] lt P (size q m m)) (hr : Γ ⊢[PRAAx] lt R (size q m m)) :
    Γ ⊢[PRAAx] eqb (pairT (adjoint q m J H A) (adjoint q m J H B))
        (pairT (adjoint q m J H P) (adjoint q m J H R)) ≐
      eqb (pairT A B) (pairT P R) := by
  refine Permutation.eqb_swap ?_ ?_
  · ipra_enter [miss,hit]
    exact miss.impE (congrPairT (adjoint_eq q m J H ((fst_pair _ _).eqSymm.eqTrans hit.fstE))
      (adjoint_eq q m J H ((snd_pair _ _).eqSymm.eqTrans hit.sndE)))
  ipra_enter [hit] with [hq,b,ha,hb,hp,hr]
  exact congrPairT (adjoint_injective hq b ha hp ((fst_pair _ _).eqSymm.eqTrans hit.fstE))
    (adjoint_injective hq b hb hr ((snd_pair _ _).eqSymm.eqTrans hit.sndE))

theorem adjoint_index_eqb (X : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (b : Γ ⊢[PRAAx] basisChange q m J H)
    (fp : Γ ⊢[PRAAx] adjoint q m J H P ≐ P) (fr : Γ ⊢[PRAAx] adjoint q m J H R ≐ R) :
    Γ ⊢[PRAAx] eqb (targetIndex q m P R (adjoint q m J H X)) (pairT P R) ≐
      eqb (sourceIndex q m P R X) (pairT P R) := by
  have h := le_trans Common.one_le_two hq
  have hp := lt_congr fp (.eqRefl _) (adjoint_lt m J H P h)
  have hr := lt_congr fr (.eqRefl _) (adjoint_lt m J H R h)
  refine (Common.congrEqb (targetIndex_adjoint X hq b fp fr) (congrPairT fp.eqSymm fr.eqSymm)).eqTrans ?_
  exact adjoint_pair_eqb hq b (mul_lt _ _ _ _ _ h) (mul_lt _ _ _ _ _ h) hp hr

#print axioms adjoint_injective
#print axioms adjoint_product
#print axioms targetIndex_adjoint
#print axioms adjoint_pair_eqb
#print axioms adjoint_index_eqb

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
