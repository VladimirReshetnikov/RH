import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCandidates
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRightUnits

/-! # The transposed action of a scalar on a candidate

Each candidate column is a row of the free matrix or a scalar written
in the same basis. The transpose acts on all columns at once. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d j i a z U : PTm n} {T D : PTm 2}

def scaled (p m d j U i : PTm n) := mul p d d (m+j) (transpose p d d U) i

def extended (p m d j a i : PTm n) := a * candidates p m d j + i

def scaling (T : PTm 2) : PTm 2 :=
  let b := sndT (sndT (var 1))
  let s := fstT (sndT b)
  let U := inst2 T (fstT (var 1)) (sndT (sndT b))
  scaled (fstT s) (fstT (sndT s)) (sndT (sndT s)) (fstT b) U (var 0)

def scaleArgs (p m d z : PTm n) := pairT (shape p m d) z

def scaleData (p m d j X a z : PTm n) := pairT a (pairT X (pairT j (scaleArgs p m d z)))

def rightUnits (T D : PTm 2) (p d z : PTm n) :=
  Fm.all (le one (var 0) ⟶ lt (var 0) (pw (Syn.shift p) (Syn.shift d)) ⟶
    mul (Syn.shift p) (Syn.shift d) (Syn.shift d) (Syn.shift d)
      (inst2 T (var 0) (Syn.shift z)) (inst2 D (var 0) (Syn.shift z)) ≐ unit (Syn.shift p) (Syn.shift d))

ipra_subst scaled [subst_mul,subst_transpose]
ipra_subst extended [subst_candidates]
ipra_subst scaleArgs [subst_shape]
ipra_subst scaleData [subst_scaleArgs]
ipra_subst rightUnits [Syn.shift_subst,Syn.subst_shift,subst_mul,subst_unit,subst_inst2]

theorem rightUnits_at (h : Γ ⊢[PRAAx] rightUnits T D p d z)
    (ha : Γ ⊢[PRAAx] le one a) (hs : Γ ⊢[PRAAx] lt a (pw p d)) :
    Γ ⊢[PRAAx] mul p d d d (inst2 T a z) (inst2 D a z) ≐ unit p d := by
  unfold rightUnits at h
  ipra_elim h at a with [ha,hs] using [subst_mul,subst_unit,subst_inst2]

theorem scaled_lt (m d j U i : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (scaled p m d j U i) (candidates p m d j) :=
  lt_congr (.eqRefl _) (candidates_eq _ _ _ _).eqSymm (mul_lt _ _ _ _ _ hp)

theorem scaling_at (T : PTm 2) (p m d j X a z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaling T) i (scaleData p m d j X a z) ≐
      scaled p m d j (inst2 T a z) i := by
  unfold scaleData scaleArgs shape
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT a (pairT X (pairT j (pairT (pairT p (pairT m d)) z)))] (scaling T) ≐ _
  simp only [scaling,subst_scaled,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair,
    fst_pair,snd_pair,fst_pair,snd_pair] using [subst_scaled,subst_inst2]

theorem scaling_spec (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] mul p d d d (inst2 T a z) (inst2 D a z) ≐ unit p d)
    (hi : Γ ⊢[PRAAx] lt i (candidates p m d j)) :
    let w := scaleData p m d j X a z
    Γ ⊢[PRAAx] lt (inst2 (scaling T) i w) (candidates p m d j) ⋏
      inst2 (scaling D) (inst2 (scaling T) i w) w ≐ i := by
  have e := scaling_at (Γ := Γ) T p m d j X a z i
  refine .andI (lt_congr e.eqSymm (.eqRefl _) (scaled_lt _ _ _ _ _ (le_trans Common.one_le_two hp))) ?_
  exact (congrInst2 _ e (.eqRefl _)).eqTrans ((scaling_at _ _ _ _ _ _ _ _ _).eqTrans
    (transpose_restore hp h (candidate_lt hi)))

theorem scaling_permutation (m j X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] mul p d d d (inst2 T a z) (inst2 D a z) ≐ unit p d) :
    Γ ⊢[PRAAx] embeds (scaling T) (scaling D) (candidates p m d j) (candidates p m d j)
      (scaleData p m d j X a z) := by
  unfold embeds
  ipra_enter [hi] with [hp,h] using [subst_scaleData,subst_candidates,subst_mul,subst_unit,subst_inst2]
  exact scaling_spec _ hp h hi

#print axioms scaling_permutation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
