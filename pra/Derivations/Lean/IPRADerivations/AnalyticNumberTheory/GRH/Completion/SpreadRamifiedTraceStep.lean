import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedTrace

/-! Differencing another coordinate preserves a zero line sum.
The new line is the difference of two old lines, with padding
at either endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedTrace

open_ipra
open SpreadRamifiedArray (unpack transform subst_transform)
open SpreadRamifiedTensor (slot subst_slot edge update difference val_congr inactive sum_update)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem edge_entry (z N p b i l x : PTm n) :
    ZT.toZ Γ (edge z i (unpack.val (slot z (index (succ z) N p b l) i) x)) =
      ZT.toZ Γ (edge z i (body.val l (key (succ z) (N*z) p (slot z b i) x))) := by
  rw [edge,edge,ZT.toZ_mul,ZT.toZ_mul,body_at]
  refine congrArg (ZT.toZ Γ (ZT.ofNat (SpreadRamifiedTensor.mask z i)) * ·) ?_
  refine val_congr _ ?_ (.eqRefl _)
  unfold slot index
  ipra_ring

theorem line_entry (z R N p b i l x : PTm n)
    (hK : Γ ⊢[PRAAx] le one (R*succ z*N)) (hp : Γ ⊢[PRAAx] lt p R)
    (hb : Γ ⊢[PRAAx] lt b N) (hi : Γ ⊢[PRAAx] lt i (succ z)) (hl : Γ ⊢[PRAAx] lt l (succ z)) :
    let y := transform (R*succ z*N) z x
    Γ ⊢[PRAAx] ZT.eq (body.val l (key (succ z) N (i*R+p) b y))
      (update z i (body.val l (key (succ z) (N*z) p (slot z b (succ i)) x))
        (body.val l (key (succ z) (N*z) p (slot z b i) x))) := by
  intro y
  have hj : Γ ⊢[PRAAx] lt (index (succ z) N p b l) (R*succ z*N) :=
    Order.mul_add_lt_mul (Order.mul_add_lt_mul hp hl) hb
  have eq : Γ ⊢[PRAAx] index (succ z) N (i*R+p) b l ≐ i*(R*succ z*N)+index (succ z) N p b l := by
    unfold index
    ipra_ring
  apply ZT.derive
  rw [body_at,val_congr unpack eq (.eqRefl _),update,ZT.toZ_sub]
  exact (difference _ _ _ _ _ hK hi hj).trans
    (congrArg₂ (· - ·) (edge_entry _ _ _ _ _ _ _) (edge_entry _ _ _ _ _ _ _))

theorem line_update (z R N p b i x : PTm n)
    (hK : Γ ⊢[PRAAx] le one (R*succ z*N)) (hp : Γ ⊢[PRAAx] lt p R)
    (hb : Γ ⊢[PRAAx] lt b N) (hi : Γ ⊢[PRAAx] lt i (succ z)) :
    Γ ⊢[PRAAx] ZT.eq (trace (succ z) N (i*R+p) b (transform (R*succ z*N) z x))
      (update z i (trace (succ z) (N*z) p (slot z b (succ i)) x)
        (trace (succ z) (N*z) p (slot z b i) x)) := by
  unfold trace
  apply sum_update
  ipra_enter [hl] with [hK,hp,hb,hi] using [subst_key,subst_slot,subst_transform]
  exact line_entry _ _ _ _ _ _ _ _ hK hp hb hi hl

theorem edge_zero (z R N p b i x : PTm n)
    (hp : Γ ⊢[PRAAx] lt p R) (hb : Γ ⊢[PRAAx] lt b N)
    (h : Γ ⊢[PRAAx] vanishes (succ z) (N*z) R x) :
    Γ ⊢[PRAAx] ZT.eq (edge z i (trace (succ z) (N*z) p (slot z b i) x)) (ZT.natLit 0) := by
  ipra_rcases lt_or_le (pred i) z as ht | ht with *
  · have e := ZT.toZ_eq (read _ _ _ _ (slot z b i) _ h hp (Order.mul_add_lt_mul hb ht))
    apply ZT.derive
    rw [edge,ZT.toZ_mul,e]
    simp
  · apply ZT.derive
    rw [inactive _ _ _ ht]
    simp

theorem line_zero (z R N p b i x : PTm n)
    (hK : Γ ⊢[PRAAx] le one (R*succ z*N)) (hp : Γ ⊢[PRAAx] lt p R)
    (hb : Γ ⊢[PRAAx] lt b N) (hi : Γ ⊢[PRAAx] lt i (succ z))
    (h : Γ ⊢[PRAAx] vanishes (succ z) (N*z) R x) :
    Γ ⊢[PRAAx] zeroLine (succ z) N (i*R+p) b (transform (R*succ z*N) z x) := by
  apply ZT.derive
  rw [ZT.toZ_eq (line_update _ _ _ _ _ _ _ hK hp hb hi),update,ZT.toZ_sub,
    ZT.toZ_eq (edge_zero _ _ _ _ _ (succ i) _ hp hb h),
    ZT.toZ_eq (edge_zero _ _ _ _ _ i _ hp hb h)]
  simp

theorem preserve (z R N x : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hN : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] vanishes (succ z) (N*z) R x) :
    Γ ⊢[PRAAx] vanishes (succ z) N (succ z*R) (transform (R*succ z*N) z x) := by
  have hK : Γ ⊢[PRAAx] le one (R*succ z*N) := by ipra_pos with [hR,hN]
  unfold vanishes
  ipra_enter [hu] with [hR,hK,h] using [subst_zeroBlock,subst_vanishes,subst_transform]
  ipra_scope u sh Δ shifting [R]
  have pos := Common.pos_of_one_le hR
  ipra_rcases div_mod_at (x := u) pos as ⟨e,hp⟩
  have hi := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) hu)
  have indexEq : Δ ⊢[PRAAx] u ≐ quo u R'*R'+rem u R' :=
    e.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  ipra_rw [indexEq] using [subst_zeroBlock]
  unfold zeroBlock
  ipra_enter [hb] with [hK,hp,hi,h] using [subst_zeroLine,subst_vanishes,subst_transform]
  exact line_zero _ _ _ _ _ _ _ hK hp hb hi h

#print axioms preserve

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedTrace
