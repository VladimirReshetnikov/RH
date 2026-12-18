import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryFamily

/-! # Pairwise products in a primary family

Equal labels identify the same weighted row. At different labels
one of the two entries vanishes in every column. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (size subst_size)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (survivors subst_survivors)
open LeanProofs.IPRA.Foundations.SignedFiberSquares
  (pairTest subst_pairTest pair_of_same pair_of_distinct tests columnTest rowTest)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D W : PTm 2} {p N z i j : PTm n} {c : ZB}

theorem same_row (g : PTm n) (h : Γ ⊢[PRAAx] constantOn D W c p N z)
    (hi : Γ ⊢[PRAAx] lt i (size p N)) (hj : Γ ⊢[PRAAx] lt j (size p N))
    (a : Γ ⊢[PRAAx] inst2 (tag D W) i (data p N z) ≐ inst2 (tag D W) j (data p N z)) :
    Γ ⊢[PRAAx] ZT.eq ((table D W c).val i g (data p N z)) ((table D W c).val j g (data p N z)) := by
  have b := tag_eq a
  have e : Γ ⊢[PRAAx] ZT.eq (term D W c p N z i g) (term D W c p N z j g) := by
    unfold term
    ipra_rw [b.andE₁,b.andE₂] using [ZT.subst_eq,ZT.subst_mul,ZB.subst_val,subst_primaryData]
    apply ZT.derive
    rw [ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_eq (constantOn_at h hi hj a)]
  exact ZT.derive ((ZT.toZ_eq (table_at _ _ _ _ _ _ _ _)).trans
    ((ZT.toZ_eq e).trans (ZT.toZ_eq (table_at _ _ _ _ _ _ _ _)).symm))

theorem different_rows (c : ZB) (g : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] components D W p N z)
    (hi : Γ ⊢[PRAAx] lt i (size p N)) (hj : Γ ⊢[PRAAx] lt j (size p N))
    (a : Γ ⊢[PRAAx] neg (inst2 (tag D W) i (data p N z) ≐ inst2 (tag D W) j (data p N z))) :
    Γ ⊢[PRAAx] ZT.eq ((table D W c).val i g (data p N z)) (ZT.ofNat zero) ⋎
      ZT.eq ((table D W c).val j g (data p N z)) (ZT.ofNat zero) := by
  rw [tag_at,tag_at] at a
  have e := primary_disjoint zero zero g (components_at h hi).andE₁ (components_at h hj).andE₁ hn
    (.impI (a.wk.impE (congrPairT Prf.hyp0.andE₁ Prf.hyp0.andE₂)))
  ipra_cases e as [left,right]
  · refine .orI₁ (ZT.derive ?_)
    rw [ZT.toZ_eq (table_at _ _ _ _ _ _ _ _)]
    simp [term,primaryData,ZT.toZ_eq left]
  refine .orI₂ (ZT.derive ?_)
  rw [ZT.toZ_eq (table_at _ _ _ _ _ _ _ _)]
  simp [term,primaryData,ZT.toZ_eq right]

theorem pairs (g : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] components D W p N z) (a : Γ ⊢[PRAAx] constantOn D W c p N z)
    (hi : Γ ⊢[PRAAx] lt i (size p N)) (hj : Γ ⊢[PRAAx] lt j (size p N)) :
    Γ ⊢[PRAAx] pairTest (tag D W) (table D W c) (data p N z) g i j := by
  ipra_cases (eq_or_ne (inst2 (tag D W) i (data p N z)) (inst2 (tag D W) j (data p N z)))
    as [eq,ne] with [hn,h,a,hi,hj]
  · exact pair_of_same eq (same_row g a hi hj eq)
  exact pair_of_distinct ne (different_rows c g hn h hi hj ne)

theorem table_tests (hn : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] components D W p N z)
    (a : Γ ⊢[PRAAx] constantOn D W c p N z) :
    Γ ⊢[PRAAx] tests (tag D W) (table D W c) (size p N) (survivors p N one) (data p N z) := by
  unfold tests columnTest rowTest
  ipra_enter [_hg,hi,hj] with [hn,h,a] using [subst_size,subst_survivors,subst_data,subst_components,
    subst_constantOn,subst_pairTest]
  exact pairs _ hn h a hi hj

#print axioms table_tests

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
