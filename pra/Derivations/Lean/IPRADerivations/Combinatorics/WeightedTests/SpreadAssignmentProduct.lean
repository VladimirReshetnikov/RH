import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentInvariance
import IPRADerivations.Combinatorics.WeightedTests.SpreadCoordinateTranspose

/-! # Compute the pairing matrix B(s)ᵀ A(0)

Its i-th row is the transpose of A(0) applied to column i of B(s).
All products are packed at the ambient dimension before restricting
the two inputs to the tested leading width. -/

set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open ResiduePivot (dot dot_comm dot_transpose transpose subst_dot matVec matVec_lt
  matVec_at subst_matVec digit_ext subst_digit blockImage)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q d k x y : PTm n}

def space (q d z : PTm n) := pairT q (pairT d z)
ipra_subst space

def productRows (A B : PTm 2) : PTm 2 :=
  let jz := sndT (var 1)
  let w := sndT jz
  let q := fstT w
  let d := fstT (sndT w)
  let col := inst2 (transpose B) (var 0) (space q d (var 1))
  matVec (transpose A) q d col (space q d (pairT zero jz))

theorem productRows_at (A B : PTm 2) (i s j q d z : PTm n) :
    let w := space q d z
    let col := inst2 (transpose B) i (space q d (atRow s j w))
    Γ ⊢[PRAAx] inst2 (productRows A B) i (atRow s j w) ≐
      matVec (transpose A) q d col (space q d (atRow zero j w)) := by
  intro w col
  change Γ ⊢[PRAAx] Syn.subst ![i,atRow s j w] (productRows A B) ≐ _
  simp only [productRows,subst_matVec,subst_space,subst_inst2,subst_pairT,PTm.subst_zero,
    subst_sndT,subst_fstT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold col w atRow space
  ipra_pair_simp using [subst_matVec,subst_inst2,subst_pairT]

theorem product_value (A B : PTm 2) (s j d z x : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let w := space q d z
    Γ ⊢[PRAAx] valAt (productRows A B) q d s j w x ≐
      matVec (transpose B) q d (valAt A q d zero j w x) (space q d (atRow s j w)) := by
  intro w
  unfold valAt w
  refine digit_ext hq (matVec_lt _ _ _ _ hq) (matVec_lt _ _ _ _ hq) ?_
  ipra_enter [hi] with [hq] using [subst_digit,subst_matVec,subst_atRow,subst_space]
  refine (matVec_at _ _ _ hq hi).eqTrans (Prf.eqTrans ?_ (matVec_at _ _ _ hq hi).eqSymm)
  ipra_rw [productRows_at A B _ _ _ _ _ _,dot_comm] using [subst_dot]
  exact (dot_transpose A _ _ _ _ hq).eqSymm

theorem product_pair (A B : PTm 2) (s j d z x y : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let w := space q d z
    Γ ⊢[PRAAx] value A B q d zero s j w x y ≐
      rem (dot q d y (valAt (productRows A B) q d s j w x)) q := by
  intro w
  unfold value w
  ipra_rw [product_value A B s j d z x hq] using [subst_dot]
  exact dot_transpose B _ _ _ _ hq

theorem product_leading (A B : PTm 2) (s j M z t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le k d)
    (hx : Γ ⊢[PRAAx] lt x (pw q k)) (hy : Γ ⊢[PRAAx] lt y (pw q k)) :
    let w := space q d z
    Γ ⊢[PRAAx] value A B q d zero s j w x y ≐
      rem (dot q k y (blockImage (rows (productRows A B)) q k s (atPlace j M (state q d M w) t) x)) q :=
  (product_pair A B s j d z x y hq).eqTrans (congrAp2 remF
    (leading_pair _ _ _ _ _ _ hq hk hx hy) (.eqRefl _))

#print axioms product_leading

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
