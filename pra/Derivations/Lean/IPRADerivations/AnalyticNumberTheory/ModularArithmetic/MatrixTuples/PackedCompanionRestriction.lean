import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCompanionBound
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameRetraction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomDual
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKrylov

/-! # Restricting a full family of companion intertwiners

When all first rows occur for CX = XU, the same holds for CZ = ZS
on a split invariant frame V with UV = VS. Extend a row y by a left
inverse L of V and take Z = XV. The left inverse need not intertwine. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (retractsVia subst_retractsVia retractsVia_at rank_eq_via reverse_via inverseKey one_kept)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d l k C U S V L : PTm n}

private theorem restrict_row {X y : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (left : Γ ⊢[PRAAx] mul p k l k L V ≐ unit p k)
    (hy : Γ ⊢[PRAAx] lt y (pw p k)) (hX : Γ ⊢[PRAAx] row p d l X zero ≐ pullRow p k l L y) :
    Γ ⊢[PRAAx] row p d k (mul p d l k X V) zero ≐ y := by
  have u := le_trans Common.one_le_two hp
  have a := (transpose_mul k l k L V u).eqSymm.eqTrans
    ((transpose_eq _ _ _ left).eqTrans (transpose_unit k hp))
  exact (row_mul (i := zero) l k X V u hd).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) hX).eqTrans
    (frame_recovers (d := one) hp a (lt_congr (.eqRefl _) (Common.pw_one _).eqSymm hy)))

/-- A split invariant frame inherits the full companion count.
The frame may have width zero. -/
theorem companion_restrict (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hd : Γ ⊢[PRAAx] le one d) (hc : Γ ⊢[PRAAx] companion p d C)
    (left : Γ ⊢[PRAAx] mul p k l k L V ≐ unit p k)
    (stable : Γ ⊢[PRAAx] mul p l l k U V ≐ mul p l k k V S)
    (full : Γ ⊢[PRAAx] homCount p l d U C ≐ pw p l) :
    Γ ⊢[PRAAx] homCount p k d S C ≐ pw p k := by
  have base := hp.andE₁
  have u := le_trans Common.one_le_two base
  have ambient := reverse_via (companion_row_retraction l U u hc)
    ((homCount_rank _ _ _ _ _).eqSymm.eqTrans
      ((homCount_comm d l C U hp).eqTrans (full.eqTrans (rank_rows p l).eqSymm)))
  have small := companion_row_retraction k S u hc
  refine (homCount_comm k d S C hp).eqTrans ((homCount_rank _ _ _ _ _).eqTrans
    ((rank_eq_via small ?_).eqTrans (rank_rows p k)))
  unfold retractsVia
  ipra_enter [hy,_ok] with [base,u,hd,ambient,small,left,stable] using
    [subst_size,subst_homData,subst_retractsVia,subst_inst2,subst_unit,subst_mul]
  ipra_scope y sh Δ shifting [p,k,l,C,d,S,L]
  have x := retractsVia_at ambient (pullRow_lt k' l' L' y u) (one_kept _ _)
  have ok := homTest_of_mul (intertwines_comp u (mul_of_homTest x.andE₂.andE₁) stable)
  have atRow := restrict_row base hd left hy ((rowKey_at _ _ _ _ _ _).eqSymm.eqTrans x.andE₂.andE₂)
  have key := (rowKey_at p' d' k' C' S' _).eqTrans atRow
  have back := (retractsVia_at small (mul_lt _ _ _ _ _ u) ok).andE₂.andE₂
  have hit := (congrInst2 (inverseKey homTest rowKey) key.eqSymm (.eqRefl _)).eqTrans back
  exact .andI (lt_congr hit.eqSymm (.eqRefl _) (mul_lt _ _ _ _ _ u)) (.andI
    (.impI (ok.wk.impE ((congrInst2 homTest hit.eqSymm.wk (.eqRefl _)).eqTrans .hyp0)))
    ((congrInst2 rowKey hit (.eqRefl _)).eqTrans key))

#print axioms companion_restrict

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
