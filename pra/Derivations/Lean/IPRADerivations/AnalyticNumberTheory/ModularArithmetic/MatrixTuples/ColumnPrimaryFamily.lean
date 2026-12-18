import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryTransform
import IPRADerivations.Algebra.FiniteFields.Words.UnitIndices
import IPRADerivations.Foundations.SignedFiberNorm

/-! # Families of primary components indexed by all nonzero field elements

The degree D and lower word W label a row. A polynomial of degree d
occurs d times. Keep the repeated rows, so no choice of orbit
representatives or denominators enters the transform. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid size subst_size)
open LeanProofs.IPRA.Foundations.SignedFiberSquares (sizes subst_sizes)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D W : PTm 2} {p N z d H i j : PTm n} {c : ZB}

def data (p N z : PTm n) := pairT (pairT p N) z

def tag (D W : PTm 2) := pairT D W

def admissible (p N d H : PTm n) :=
  valid p d H ⋏ neg (d ≐ one ⋏ H ≐ zero) ⋏ le one (quo N d) ⋏ N ≐ d*quo N d

def components (D W : PTm 2) (p N z : PTm n) :=
  let x := data (Syn.shift p) (Syn.shift N) (Syn.shift z)
  Fm.all (lt (var 0) (size (Syn.shift p) (Syn.shift N)) ⟶
    admissible (Syn.shift p) (Syn.shift N) (inst2 D (var 0) x) (inst2 W (var 0) x))

def sameWeight (D W : PTm 2) (c : ZB) (p N z i : PTm n) :=
  let x := data (Syn.shift p) (Syn.shift N) (Syn.shift z)
  let L := size (Syn.shift p) (Syn.shift N)
  Fm.all (lt (var 0) L ⟶ inst2 (tag D W) (Syn.shift i) x ≐ inst2 (tag D W) (var 0) x ⟶
    ZT.eq (c.val (Syn.shift i) L) (c.val (var 0) L))

def constantOn (D W : PTm 2) (c : ZB) (p N z : PTm n) :=
  Fm.all (lt (var 0) (size (Syn.shift p) (Syn.shift N)) ⟶
    sameWeight D W c (Syn.shift p) (Syn.shift N) (Syn.shift z) (var 0))

def term (D W : PTm 2) (c : ZB) (p N z i g : PTm n) :=
  let x := data p N z
  c.val i (size p N) * primary.val g (primaryData p N (inst2 D i x) (inst2 W i x))

def table (D W : PTm 2) (c : ZB) : ZB3 :=
  let v := term D W c (fstT (fstT (var 2))) (sndT (fstT (var 2))) (sndT (var 2)) (var 0) (var 1)
  ⟨v.pos,v.neg⟩

def arguments (p N z : PTm n) := pairT (size p N) (data p N z)

ipra_subst data
ipra_subst admissible [subst_valid,quo]
ipra_subst components [Syn.shift_subst,Syn.subst_shift,subst_size,subst_admissible,subst_inst2,subst_data]
ipra_subst sameWeight [Syn.shift_subst,Syn.subst_shift,subst_size,subst_inst2,subst_data,ZT.subst_eq,ZB.subst_val]
ipra_subst constantOn [Syn.shift_subst,Syn.subst_shift,subst_size,subst_sameWeight]
ipra_subst term [ZT.subst_mul,ZB.subst_val,subst_data,subst_size,subst_primaryData,subst_inst2]
ipra_subst arguments [subst_size,subst_data]

theorem tag_at (D W : PTm 2) (i x : PTm n) :
    inst2 (tag D W) i x = pairT (inst2 D i x) (inst2 W i x) := by
  simp only [tag,inst2,subst_pairT]

theorem tag_eq {x : PTm n} (a : Γ ⊢[PRAAx] inst2 (tag D W) i x ≐ inst2 (tag D W) j x) :
    Γ ⊢[PRAAx] (inst2 D i x ≐ inst2 D j x) ⋏ (inst2 W i x ≐ inst2 W j x) := by
  rw [tag_at,tag_at] at a
  exact .andI ((fst_pair _ _).eqSymm.eqTrans ((congrFst a).eqTrans (fst_pair _ _)))
    ((snd_pair _ _).eqSymm.eqTrans ((congrSnd a).eqTrans (snd_pair _ _)))

theorem components_at (h : Γ ⊢[PRAAx] components D W p N z)
    (hi : Γ ⊢[PRAAx] lt i (size p N)) :
    let x := data p N z
    Γ ⊢[PRAAx] admissible p N (inst2 D i x) (inst2 W i x) := by
  unfold components at h
  ipra_elim h at i with [hi] using [subst_size,subst_admissible,subst_data,subst_inst2]

theorem constantOn_at (h : Γ ⊢[PRAAx] constantOn D W c p N z)
    (hi : Γ ⊢[PRAAx] lt i (size p N)) (hj : Γ ⊢[PRAAx] lt j (size p N))
    (a : Γ ⊢[PRAAx] inst2 (tag D W) i (data p N z) ≐ inst2 (tag D W) j (data p N z)) :
    Γ ⊢[PRAAx] ZT.eq (c.val i (size p N)) (c.val j (size p N)) := by
  have b : Γ ⊢[PRAAx] sameWeight D W c p N z i := by
    unfold constantOn at h
    ipra_elim h at i with [hi] using [subst_size,subst_sameWeight]
  unfold sameWeight at b
  ipra_elim b at j with [hj,a] using [subst_size,subst_data,subst_inst2,ZT.subst_eq,ZB.subst_val]

theorem table_at (D W : PTm 2) (c : ZB) (p N z i g : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((table D W c).val i g (data p N z)) (term D W c p N z i g) := by
  change Γ ⊢[PRAAx] ZT.eq ((term D W c (fstT (fstT (var 2))) (sndT (fstT (var 2))) (sndT (var 2))
    (var 0) (var 1)).subst ![i,g,data p N z]) _
  simp [subst_term,subst_sndT,subst_fstT]
  unfold data
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair] using [subst_term,ZT.subst_eq]
  exact ZT.derive rfl

#print axioms table_at
#print axioms constantOn_at

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
