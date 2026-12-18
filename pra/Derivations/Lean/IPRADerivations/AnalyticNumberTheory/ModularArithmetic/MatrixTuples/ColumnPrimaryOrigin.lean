import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryPairs

/-! # Evaluating the full primary transform on unipotent matrices

The label at exponent zero is X − 1. All other labels vanish at
each matrix on its primary support, and the matching fiber has size one. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.Algebra.FiniteFields (linear_one primarySupport subst_primarySupport)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid size subst_size)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open LeanProofs.IPRA.Foundations.SignedFiberSquares (sizes count indicator indicator_at)
open LeanProofs.IPRA.Combinatorics.FrameMoments (alternatingProduct)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D W : PTm 2} {p N z i g : PTm n} {c : ZB}

def starts (D W : PTm 2) (p N z : PTm n) :=
  let x := data p N z
  inst2 D zero x ≐ one ⋏ inst2 W zero x ≐ monus p one

ipra_subst starts [subst_inst2,subst_data]

theorem first_at (c : ZB) (g : PTm n) (v : Γ ⊢[PRAAx] starts D W p N z) :
    Γ ⊢[PRAAx] ZT.eq ((table D W c).val zero g (data p N z))
      (c.val zero (size p N) * primary.val g (primaryData p N one (monus p one))) := by
  have e := table_at (Γ := Γ) D W c p N z zero g
  unfold term at e
  ipra_rw [v.andE₁,v.andE₂] at e using [ZT.subst_eq,ZT.subst_mul,ZB.subst_val,subst_primaryData]
  exact e

theorem starts_at (c : ZB) (hp : Γ ⊢[PRAAx] le one (ap1 primeCode p))
    (hn : Γ ⊢[PRAAx] le one N) (v : Γ ⊢[PRAAx] starts D W p N z) :
    Γ ⊢[PRAAx] ZT.eq ((table D W c).val zero zero (data p N z))
      (c.val zero (size p N) * alternatingProduct p (pred N)) := by
  apply ZT.derive
  rw [ZT.toZ_eq (first_at c zero v),ZT.toZ_mul,ZT.toZ_mul]
  exact congrArg (_ * ·) (ZT.toZ_eq (primary_zero zero hp hn))

theorem tag_of_eq {x j : PTm n} (e : Γ ⊢[PRAAx] inst2 D i x ≐ inst2 D j x)
    (f : Γ ⊢[PRAAx] inst2 W i x ≐ inst2 W j x) :
    Γ ⊢[PRAAx] inst2 (tag D W) i x ≐ inst2 (tag D W) j x := by
  rw [tag_at,tag_at]
  exact congrPairT e f

theorem support_test (hn : Γ ⊢[PRAAx] le one N) (hl : Γ ⊢[PRAAx] le one (size p N))
    (h : Γ ⊢[PRAAx] components D W p N z) (a : Γ ⊢[PRAAx] constantOn D W c p N z)
    (v : Γ ⊢[PRAAx] starts D W p N z)
    (hs : Γ ⊢[PRAAx] primarySupport p N N one (monus p one) (packedWord p N g) ≐ one) (hi : Γ ⊢[PRAAx] lt i (size p N)) :
    let x := data p N z
    Γ ⊢[PRAAx] ZT.eq ((table D W c).val i g x)
      ((table D W c).val zero g x * ZT.ofNat (eqb (inst2 (tag D W) zero x) (inst2 (tag D W) i x))) := by
  ipra_cases (eq_or_ne (inst2 (tag D W) zero (data p N z)) (inst2 (tag D W) i (data p N z)))
    as [eq,ne] with [hn,hl,h,a,v,hi,hs]
  · apply ZT.derive
    rw [ZT.toZ_mul,ZT.toZ_ofNat,natEq (eqb_of_eq eq),ZT.toZ_eq (same_row g a hl hi eq)]
    simp
  have b := (components_at h hi).andE₁
  have d := primary_excluded zero b (linear_one b.andE₁) hn (by
    ipra_enter [u] with [ne,v]
    refine ne.impE ?_
    exact tag_of_eq (v.andE₁.eqTrans u.andE₁.eqSymm) (v.andE₂.eqTrans u.andE₂.eqSymm)) hs
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_ofNat,natEq (eqb_of_ne ne),ZT.toZ_eq (table_at _ _ _ _ _ _ _ _)]
  simp [term,primaryData,ZT.toZ_eq d]

theorem origin_test (hn : Γ ⊢[PRAAx] le one N) (hl : Γ ⊢[PRAAx] le one (size p N))
    (h : Γ ⊢[PRAAx] components D W p N z) (a : Γ ⊢[PRAAx] constantOn D W c p N z)
    (v : Γ ⊢[PRAAx] starts D W p N z) (hi : Γ ⊢[PRAAx] lt i (size p N)) :
    let x := data p N z
    Γ ⊢[PRAAx] ZT.eq ((table D W c).val i zero x)
      ((table D W c).val zero zero x * ZT.ofNat (eqb (inst2 (tag D W) zero x) (inst2 (tag D W) i x))) :=
  support_test hn hl h a v (identity_support (components_at h hi).andE₁.andE₁ hn) hi

theorem transform_supported (hn : Γ ⊢[PRAAx] le one N) (hl : Γ ⊢[PRAAx] le one (size p N))
    (h : Γ ⊢[PRAAx] components D W p N z) (a : Γ ⊢[PRAAx] constantOn D W c p N z)
    (s : Γ ⊢[PRAAx] sizes (tag D W) D (size p N) (data p N z))
    (v : Γ ⊢[PRAAx] starts D W p N z)
    (hs : Γ ⊢[PRAAx] primarySupport p N N one (monus p one) (packedWord p N g) ≐ one) :
    Γ ⊢[PRAAx] ZT.eq ((table D W c).cols.val g (arguments p N z))
      (c.val zero (size p N) * primary.val g (primaryData p N one (monus p one))) := by
  let x := data p N z
  have m : Γ ⊢[PRAAx] LeanProofs.IPRA.Foundations.SignedFiberSquares.count (tag D W) (size p N) x zero ≐ one := by
    unfold sizes at s
    refine Prf.eqTrans ?_ v.andE₁
    have h₀ : Γ ⊢[PRAAx] lt zero (size p N) := hl
    ipra_elim s at zero with [h₀] using [LeanProofs.IPRA.Foundations.SignedFiberSquares.subst_count,
      subst_data,subst_size,subst_inst2,x]
  have b := ZB.toZ_sum_scale (Γ := Γ) (table D W c).colBody (ZB.ofNat (indicator (tag D W)))
    ((table D W c).val zero g x) (size p N) (pairT g x) (pairT (inst2 (tag D W) zero x) x) (by
      ipra_enter [hi] with [hn,hl,h,a,v,hs] using [x,subst_primarySupport,subst_packedWord,subst_data,subst_size,subst_components,subst_constantOn,
        subst_starts,ZB3.subst_val,subst_inst2,ZB.subst_val]
      apply ZT.derive
      rw [ZT.toZ_eq (ZB3.colBody_val _ _ _ _),ZT.toZ_eq (support_test hn hl h a v hs hi)]
      simp only [ZT.toZ_mul,ZT.toZ_ofNat,ZB.toZ_val,ZB.ofNat,natEq (indicator_at _ _ _ _)]
      simp [inst2])
  apply ZT.derive
  unfold arguments
  unfold LeanProofs.IPRA.Foundations.SignedFiberSquares.count at m
  rw [ZT.toZ_eq (ZB3.cols_val _ _ _ _),b,ZB.toZ_sum_ofNat,natEq m,Q.mk_one,map_one,_root_.mul_one]
  exact ZT.toZ_eq (first_at c g v)

theorem transform_origin (hn : Γ ⊢[PRAAx] le one N) (hl : Γ ⊢[PRAAx] le one (size p N))
    (h : Γ ⊢[PRAAx] components D W p N z) (a : Γ ⊢[PRAAx] constantOn D W c p N z)
    (s : Γ ⊢[PRAAx] sizes (tag D W) D (size p N) (data p N z))
    (v : Γ ⊢[PRAAx] starts D W p N z) :
    Γ ⊢[PRAAx] ZT.eq ((table D W c).cols.val zero (arguments p N z))
      (c.val zero (size p N) * alternatingProduct p (pred N)) := by
  have hp := (components_at h (show Γ ⊢[PRAAx] lt zero _ from hl)).andE₁.andE₁
  apply ZT.derive
  rw [ZT.toZ_eq (transform_supported hn hl h a s v (identity_support hp hn)),ZT.toZ_mul,ZT.toZ_mul]
  exact congrArg (_ * ·) (ZT.toZ_eq (primary_zero zero hp hn))

#print axioms first_at
#print axioms support_test
#print axioms transform_supported
#print axioms transform_origin

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
