import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitTranslation
import IPRADerivations.Foundations.SignedMatrixProduct

/-! # Exchanging the two weights of a multiplicative moment

For a fixed signed array f the kernel f([ij]) is symmetric. Consequently
summing its moments against a second array gives the same result with
the two arrays interchanged. The equality is integral and no condition
on either support or the modulus is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def moment (f y : ZB) (N x z s : PTm n) := ZB.dot (pull f) y N (params N s x) z
ipra_subst moment [ZB.subst_dot,subst_params]

def moments (f y : ZB) : ZB :=
  ZB.bundle (k := 2) (moment f y (var 1) (var 2) (var 3) (var 0))

theorem moments_at (f y : ZB) (N x z s : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((moments f y).val s (params N x z)) (moment f y N x z s) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 2)
    (moment f y (var 1) (var 2) (var 3) (var 0)) s ![N,x,z]
  rw [subst_moment] at h
  exact h

def pairing (f y b : ZB) (N x z w : PTm n) :=
  ZB.dot (moments f y) b N (params N x z) w
ipra_subst pairing [ZB.subst_dot,subst_params]

private def table (f y b : ZB) : ZB :=
  ZB.bundle (k := 4)
    (b.val (var 1) (var 5) * (f.val (rem (var 1 * var 0) (var 2)) (var 3) * y.val (var 0) (var 4)))

private def data (N x z w : PTm n) := pairT N (params x z w)
ipra_subst data [subst_params,subst_pairT]

private theorem table_at (f y b : ZB) (N x z w i j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((table f y b).val j (pairT i (data N x z w)))
      (b.val i w * (f.val (rem (i*j) N) x * y.val j z)) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 4)
    (b.val (var 1) (var 5) * (f.val (rem (var 1 * var 0) (var 2)) (var 3) * y.val (var 0) (var 4)))
    j ![i,N,x,z,w]
  simp only [ZT.subst_mul,ZB.subst_val,rem,subst_ap2,Syn.subst_var,Matrix.cons_val,PTm.subst_mul] at h
  exact h

private theorem entry (f y b : ZB) (N x z w i j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((table f y b).val j (pairT i (data N x z w)))
      (b.val i w * (ZB.dotBody (pull f) y).val j (pairT (params N i x) z)) := by
  ipra_zlc table_at (Γ := Γ) f y b N x z w i j -
    ZT.toZ Γ (b.val i w) * ZB.dot_at (Γ := Γ) (pull f) y (params N i x) z j -
    ZT.toZ Γ (b.val i w) * ZT.toZ Γ (y.val j z) * pull_at (Γ := Γ) f N i x j

private theorem row (f y b : ZB) (N x z w i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((ZB.dotBody (moments f y) b).val i (pairT (params N x z) w))
      ((table f y b).sum N (pairT i (data N x z w))) := by
  have scaled := ZB.toZ_sum_scale (Γ := Γ) (table f y b) (ZB.dotBody (pull f) y)
    (b.val i w) N (pairT i (data N x z w)) (pairT (params N i x) z) (by
      ipra_enter [_hj] using [subst_pairT,subst_params,subst_data,ZB.subst_val]
      exact entry f y b _ _ _ _ _ _)
  ipra_lc [moment,ZB.dot] ZT.toZ_eq (ZB.dot_at (Γ := Γ) (moments f y) b (params N x z) w i) +
    ZT.toZ Γ (b.val i w) * ZT.toZ_eq (moments_at (Γ := Γ) f y N x z i) - scaled

private theorem symmetric (f y b : ZB) (N x z w i j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((table f y b).val j (pairT i (data N x z w)))
      ((table f b y).val i (pairT j (data N x w z))) := by
  have eq : Γ ⊢[PRAAx] rem (i*j) N ≐ rem (j*i) N := rem_of_eq (mul_comm i j)
  have swap := ZB.toZ_val_congr f eq (.eqRefl x)
  ipra_lc ZT.toZ_eq (table_at (Γ := Γ) f y b N x z w i j) -
    ZT.toZ_eq (table_at (Γ := Γ) f b y N x w z j i) +
    ZT.toZ Γ (b.val i w) * ZT.toZ Γ (y.val j z) * swap

theorem pairing_symm (f y b : ZB) (N x z w : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (pairing f y b N x z w) (pairing f b y N x w z) := by
  unfold pairing ZB.dot
  refine ZB.sum_exchange _ (table f y b) _ (table f b y) N N _ (data N x z w) _ (data N x w z)
    ?_ ?_ ?_
  · ipra_enter [_hi] using [subst_pairT,subst_params,subst_data]
    exact row f y b _ _ _ _ _
  · ipra_enter [_hj] using [subst_pairT,subst_params,subst_data]
    exact row f b y _ _ _ _ _
  · ipra_enter [_hi,_hj] using [subst_pairT,subst_params,subst_data]
    exact symmetric f y b _ _ _ _ _ _

#print axioms subst_moment
#print axioms moments_at
#print axioms subst_pairing
#print axioms pairing_symm

end LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation
