import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedInitial
import IPRADerivations.Foundations.BoundedInductTactic

/-! The matrix formed by the unit inputs acts on any signed vector
by exactly the same program as the iterated difference transform. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedTensor

open_ipra
open SpreadRamifiedArray (unpack)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def agrees (c z f x k i : PTm n) :=
  ZT.eq (partialSum c z f k i x (c*pw z f)) (unpack.val i (stage c z f x k))

def linear (c z f x k : PTm n) :=
  Fm.all (lt (var 0) (width (Syn.shift c) (Syn.shift z) (Syn.shift f) (Syn.shift k)) ⟶
    agrees (Syn.shift c) (Syn.shift z) (Syn.shift f) (Syn.shift x) (Syn.shift k) (var 0))

ipra_subst agrees [ZT.eq]
ipra_subst linear [Syn.subst_shift,Syn.shift_subst]

theorem at_index (c z f x k i : PTm n) (h : Γ ⊢[PRAAx] linear c z f x k)
    (hi : Γ ⊢[PRAAx] lt i (width c z f k)) :
    Γ ⊢[PRAAx] agrees c z f x k i := by
  have row : Γ ⊢[PRAAx] lt i (width c z f k) ⟶ agrees c z f x k i := by
    ipra_simpa_inst [linear,Fm.subst_imp,subst_lt,subst_width,subst_agrees] using h.allE i
  exact row.impE hi

theorem edge_agrees (c z f x k i j : PTm n) (hk : Γ ⊢[PRAAx] lt k f)
    (hj : Γ ⊢[PRAAx] lt j (rows c z f k)) (h : Γ ⊢[PRAAx] linear c z f x k) :
    Γ ⊢[PRAAx] ZT.eq (edge z i (partialSum c z f k (slot z j i) x (c*pw z f)))
      (edge z i (unpack.val (slot z j i) (stage c z f x k))) := by
  ipra_rcases lt_or_le (pred i) z as ht | ht with *
  · have fit := lt_congr (.eqRefl _) (incoming _ _ _ _ hk).eqSymm (Order.mul_add_lt_mul hj ht)
    have e := ZT.toZ_eq (at_index c z f x k (slot z j i) h fit)
    apply ZT.derive
    rw [edge,edge,ZT.toZ_mul,ZT.toZ_mul,e]
  · exact ZT.derive ((inactive _ _ _ ht).trans (inactive _ _ _ ht).symm)

theorem row_agrees (c z f x k i j : PTm n)
    (hK : Γ ⊢[PRAAx] le one (rows c z f k)) (hk : Γ ⊢[PRAAx] lt k f)
    (hi : Γ ⊢[PRAAx] lt i (succ z)) (hj : Γ ⊢[PRAAx] lt j (rows c z f k))
    (h : Γ ⊢[PRAAx] linear c z f x k) :
    Γ ⊢[PRAAx] agrees c z f x (succ k) (i*rows c z f k+j) := by
  have result := (val_congr unpack (.eqRefl (i*rows c z f k+j)) (advance (Γ := Γ) c z f x k)).trans
    (difference _ _ _ _ _ hK hi hj)
  apply ZT.derive
  rw [ZT.toZ_eq (matrix_update c z f k i j x _ hK hi hj),update,ZT.toZ_sub,
    ZT.toZ_eq (edge_agrees _ _ _ _ _ (succ i) _ hk hj h),
    ZT.toZ_eq (edge_agrees _ _ _ _ _ i _ hk hj h),result]

theorem linear_step (c z f x k : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (hk : Γ ⊢[PRAAx] lt k f) (h : Γ ⊢[PRAAx] linear c z f x k) :
    Γ ⊢[PRAAx] linear c z f x (succ k) := by
  have hK : Γ ⊢[PRAAx] le one (rows c z f k) := by ipra_pos with [hc,hz] using [rows]
  unfold linear
  ipra_enter [ht] with [hK,hk,h] using [subst_linear,subst_width,subst_rows,subst_agrees]
  ipra_scope t sh Δ shifting [c,z,f,k]
  let K := rows c' z' f' k'
  have pos := Common.pos_of_one_le hK
  ipra_rcases div_mod_at (x := t) pos as ⟨e,hj⟩
  have hi := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) ((outgoing _ _ _ _).eqTrans (mul_comm _ _)) ht)
  have index : Δ ⊢[PRAAx] t ≐ quo t K*K+rem t K := e.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  ipra_rw [index] using [subst_agrees]
  exact row_agrees _ _ _ _ _ _ _ hK hk hi hj h

theorem linear_upto (c z f x t : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) (ht : Γ ⊢[PRAAx] le t f) :
    Γ ⊢[PRAAx] linear c z f x t := by
  ipra_binduct_upto t using [subst_linear]
  · have dim : Γ ⊢[PRAAx] width c z f zero ≐ c*pw z f := by
      unfold width
      ipra_rw [pw_zero,monus_zero]
      ipra_ring
    unfold linear
    ipra_enter [hi] with [dim] using [subst_width,subst_agrees]
    exact initial_sum _ _ _ _ _ (lt_congr (.eqRefl _) dim hi)
  · ipra_step [ih,hi] with [hc,hz,ht] using [subst_linear]
    exact linear_step _ _ _ _ _ hc hz (lt_of_lt_of_le hi ht) ih

theorem expand_at (c z f i x : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (hi : Γ ⊢[PRAAx] lt i (c*pw (succ z) f)) :
    ZT.toZ Γ (combination.sum (c*pw z f) (data c z f i x)) =
      ZT.toZ Γ (unpack.val i (tensor c z f x)) := by
  have dim : Γ ⊢[PRAAx] width c z f f ≐ c*pw (succ z) f := by
    unfold width
    ipra_rw [monus_self,pw_zero]
    ipra_ring
  exact ZT.toZ_eq (at_index _ _ _ _ _ i (linear_upto c z f x f hc hz (le_refl _))
    (lt_congr (.eqRefl _) dim.eqSymm hi))

#print axioms expand_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedTensor
