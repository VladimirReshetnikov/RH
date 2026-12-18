import IPRADerivations.Foundations.SignedFiberSquares

/-! # Norm transfer for repeated rows of a signed table

If the squared norm of each row, with its multiplicity and a common
factor, agrees with a fixed multiple of a scalar square, summing
the rows gives the corresponding identity for the two norms. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Foundations.SignedFiberSquares

open_ipra exports
open SignedGram (square square_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : ZB3} {K D : PTm 2}
variable {L G x i c b y : PTm n} {f : ZB}

def energy (D : PTm 2) (A : ZB3) (G x i : PTm n) :=
  ZT.ofNat (inst2 D i x) * (square A.rowBody).sum G (pairT i x)

def scaledRows (D : PTm 2) (A : ZB3) (f : ZB) (L G x y c b : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    ZT.eq (ZT.ofNat (Syn.shift c) * energy D A (Syn.shift G) (Syn.shift x) (var 0))
      (ZT.ofNat (Syn.shift b) * ZT.sq (f.val (var 0) (Syn.shift y))))

ipra_subst energy [ZT.subst_mul,ZT.subst_ofNat,subst_inst2,ZB.subst_sum]
ipra_subst scaledRows [Syn.shift_subst,Syn.subst_shift,ZT.subst_eq,ZT.subst_mul,ZT.subst_ofNat,
  subst_energy,ZT.subst_sq,ZB.subst_val]

theorem weighted_row (D : PTm 2) (A : ZB3) (G x i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((weighted D A).rows.val i (pairT G x)) (energy D A G x i) := by
  apply ZT.derive
  unfold energy
  rw [ZT.toZ_eq (ZB3.rows_val _ _ _ _),ZT.toZ_mul]
  apply ZB.toZ_sum_scale
  ipra_enter [_hg] using [ZT.subst_ofNat,subst_inst2,ZB.subst_val]
  apply ZT.derive
  rw [ZT.toZ_eq (ZB3.rowBody_val _ _ _ _),weighted_at,square_at,ZT.toZ_mul,ZT.toZ_mul,
    ZT.toZ_sq,ZT.toZ_sq,ZT.toZ_eq (ZB3.rowBody_val _ _ _ _)]

theorem sum_squares (s : Γ ⊢[PRAAx] sizes K D L x) (h : Γ ⊢[PRAAx] tests K A L G x) :
    ZT.toZ Γ ((square A.cols).sum G (pairT L x)) =
      ZT.toZ Γ ((weighted D A).rows.sum L (pairT G x)) := by
  rw [ZB3.toZ_fubini]
  apply ZB.toZ_sum_congr
  ipra_enter [hg] with [s] using [subst_sizes,ZB.subst_val]
  exact column_square s (h.allOpen.wk.impE hg)

theorem norm (s : Γ ⊢[PRAAx] sizes K D L x) (h : Γ ⊢[PRAAx] tests K A L G x)
    (e : Γ ⊢[PRAAx] scaledRows D A f L G x y c b) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat c * (square A.cols).sum G (pairT L x))
      (ZT.ofNat b * (square f).sum L y) := by
  apply ZT.derive
  rw [ZT.toZ_mul,sum_squares s h,← ZT.toZ_mul]
  refine ZT.toZ_eq (ZB.scaled_sum_eq _ _ _ _ _ _ _ ?_)
  ipra_enter [hi] using [ZT.subst_ofNat,ZB.subst_val]
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_eq (weighted_row _ _ _ _ _),← ZT.toZ_mul,square_at]
  exact ZT.toZ_eq (e.allOpen.wk.impE hi)

#print axioms weighted_row
#print axioms norm

end LeanProofs.IPRA.Foundations.SignedFiberSquares
