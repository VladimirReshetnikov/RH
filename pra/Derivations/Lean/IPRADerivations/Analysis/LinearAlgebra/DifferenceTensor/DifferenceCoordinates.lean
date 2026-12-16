import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.DifferencePrefix

/-! # Equality of signed grid coordinates

A signed value may have several codes. Transport a line sum and
a transposed difference using equality of the decoded values. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.SpreadRamifiedTrace

open_ipra
open SpreadRamifiedArray (unpack transform subst_transform)
open SpreadRamifiedTensor (slot subst_slot edge difference inactive subst_val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def equalAt (x y i : PTm n) := ZT.eq (unpack.val i x) (unpack.val i y)
def same (m x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ equalAt (Syn.shift x) (Syn.shift y) (var 0))

ipra_subst equalAt [ZT.eq]
ipra_subst same [Syn.subst_shift,Syn.shift_subst]

theorem same_at {m x y i : PTm n} (eq : Γ ⊢[PRAAx] same m x y)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx] equalAt x y i := by
  ipra_elim eq at i with [hi] using [same,subst_equalAt]

theorem same_refl (m x : PTm n) : Γ ⊢[PRAAx] same m x x := by
  unfold same
  ipra_enter [_hi] using [subst_equalAt]
  exact ZT.derive rfl

theorem same_trans {m x y z : PTm n} (a : Γ ⊢[PRAAx] same m x y) (b : Γ ⊢[PRAAx] same m y z) :
    Γ ⊢[PRAAx] same m x z := by
  unfold same
  ipra_enter [hi] with [a,b] using [subst_equalAt,subst_same]
  exact ZT.derive ((ZT.toZ_eq (same_at a hi)).trans (ZT.toZ_eq (same_at b hi)))

theorem restore_rows (K z x : PTm n) (hK : Γ ⊢[PRAAx] le one K) (hz : Γ ⊢[PRAAx] le one z)
    (h : Γ ⊢[PRAAx] vanishes (succ z) K one x) :
    Γ ⊢[PRAAx] same (succ z*K) (transform K z (peel K z x)) x := by
  unfold same
  ipra_enter [hu] with [hK,hz,h] using [subst_equalAt,subst_transform,subst_peel,subst_vanishes]
  ipra_scope u sh Δ shifting [K]
  have pos := Common.pos_of_one_le hK
  ipra_rcases div_mod_at (x := u) pos as ⟨e,hj⟩
  have hi := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) hu)
  have addr : Δ ⊢[PRAAx] u ≐ quo u K'*K'+rem u K' := e.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  ipra_rw [addr] using [subst_equalAt]
  exact restore _ _ _ _ _ hK hz hj hi h

theorem same_edge (K z x y i j : PTm n) (eq : Γ ⊢[PRAAx] same (K*z) x y)
    (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] ZT.eq (edge z i (unpack.val (slot z j i) x)) (edge z i (unpack.val (slot z j i) y)) := by
  ipra_cases (lt_or_le (pred i) z) as [inside,outside] with [eq,hj]
  · have h := ZT.toZ_eq (same_at eq (Order.mul_add_lt_mul hj inside))
    apply ZT.derive
    rw [edge,edge,ZT.toZ_mul,ZT.toZ_mul,slot,h]
  · exact ZT.derive ((inactive _ _ _ outside).trans (inactive _ _ _ outside).symm)

private theorem same_cell (K z x y i j : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (eq : Γ ⊢[PRAAx] same (K*z) x y)
    (hi : Γ ⊢[PRAAx] lt i (succ z)) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] equalAt (transform K z x) (transform K z y) (i*K+j) := by
  apply ZT.derive
  rw [difference _ _ x _ _ hK hi hj,difference _ _ y _ _ hK hi hj,
    ZT.toZ_eq (same_edge _ _ _ _ (succ i) _ eq hj),ZT.toZ_eq (same_edge _ _ _ _ i _ eq hj)]

theorem same_transform (K z x y : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (eq : Γ ⊢[PRAAx] same (K*z) x y) :
    Γ ⊢[PRAAx] same (succ z*K) (transform K z x) (transform K z y) := by
  unfold same
  ipra_enter [hu] with [hK,eq] using [subst_equalAt,subst_transform,subst_same]
  ipra_scope u sh Δ shifting [K]
  have pos := Common.pos_of_one_le hK
  ipra_rcases div_mod_at (x := u) pos as ⟨e,hj⟩
  have hi := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) hu)
  have addr : Δ ⊢[PRAAx] u ≐ quo u K'*K'+rem u K' := e.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  ipra_rw [addr] using [subst_equalAt]
  exact same_cell _ _ _ _ _ _ hK eq hi hj

theorem trace_congr (Z N R p b x y : PTm n)
    (hp : Γ ⊢[PRAAx] lt p R) (hb : Γ ⊢[PRAAx] lt b N)
    (eq : Γ ⊢[PRAAx] same (R*Z*N) x y) :
    ZT.toZ Γ (trace Z N p b x) = ZT.toZ Γ (trace Z N p b y) := by
  apply ZB.toZ_sum_congr
  ipra_enter [hl] with [hp,hb,eq] using [subst_key,subst_same]
  apply ZT.derive
  rw [body_at,body_at]
  exact ZT.toZ_eq (same_at eq (Order.mul_add_lt_mul (Order.mul_add_lt_mul hp hl) hb))

#print axioms restore_rows
#print axioms same_transform
#print axioms trace_congr

end LeanProofs.IPRA.Analysis.SpreadRamifiedTrace
