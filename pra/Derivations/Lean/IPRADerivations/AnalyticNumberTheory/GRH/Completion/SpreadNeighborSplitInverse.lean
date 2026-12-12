import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSplitProduct

/-! Read the trace pairing on a split unit vector. Each vector
selects a single coordinate at a single place, on the opposite
side of the split. Thus a right inverse in split coordinates
determines the images of the columns of its own trace matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitInverse

open_ipra
open SpreadNeighborIntegralBasis (Basis data subst_data)
open SpreadNeighborMatrix (transpose transpose_at)
open SpreadNeighborKernel (body_at)
open SpreadNeighborTraceTable (gram)
open SpreadNeighborContract (inner subst_inner flip)
open SpreadNeighborSplitProduct (side body body_value cross term evaluate matchesAll subst_matchesAll)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def axis : PTm 2 :=
  eqb (fstT (sndT (var 1))) (fstT (var 1)) * eqb (sndT (sndT (var 1))) (var 0)

def slice (A : PTm 2) : PTm 2 :=
  let z := sndT (var 1)
  inst2 A (fstT z) (pairT (var 0) (pairT (fstT (var 1)) (sndT z)))

theorem axis_at (l h a t : PTm n) :
    Γ ⊢[PRAAx] inst2 axis t (pairT l (pairT h a)) ≐ eqb h l * eqb a t := by
  ipra_eval [axis]

theorem slice_at (A : PTm 2) (l j y a : PTm n) :
    Γ ⊢[PRAAx] inst2 (slice A) a (pairT l (pairT j y)) ≐ inst2 A j (pairT a (pairT l y)) := by
  change Γ ⊢[PRAAx] Syn.subst ![a,pairT l (pairT j y)] (slice A) ≐ _
  simp only [slice,subst_inst2,subst_fstT,subst_sndT,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair]

variable {a i f h : PTm n}

theorem along_axis (A : PTm 2) (j y l h : PTm n) (ha : Γ ⊢[PRAAx] lt a (succ i)) :
    Γ ⊢[PRAAx] side A axis i j y l (pairT h a) ≐ eqb h l * inst2 (slice A) a (pairT l (pairT j y)) := by
  refine .eqTrans ?_ (congrMul (.eqRefl _) ((sum_delta (transpose A) ha).eqTrans
    ((transpose_at _ _ _ _).eqTrans (slice_at _ _ _ _ _).eqSymm)))
  apply sum_scale_bounded
  ipra_enter [ht]
  rw [inst2_dB]
  ipra_rw [body_at,axis_at,fst_pair,snd_pair]
  ipra_ring

theorem along_zero (A : PTm 2) (i j y l z : PTm n) :
    Γ ⊢[PRAAx] side A zero i j y l z ≐ zero := by
  apply sum_zero_of_bounded
  ipra_enter [ht]
  ipra_rw [body_at]
  simp only [inst2,PTm.subst_zero]
  exact mul_zero _

theorem select_first (B : Basis) (j y : PTm n) (hh : Γ ⊢[PRAAx] lt h f)
    (ha : Γ ⊢[PRAAx] lt a (succ i)) :
    Γ ⊢[PRAAx] cross B axis zero i f j y (pairT h a) ≐
      inst2 (slice B.second) a (pairT h (pairT j y)) := by
  refine .eqTrans ?_ (sum_delta (SpreadNeighborMatrix.transpose (slice B.second)) hh |>.eqTrans
    (transpose_at _ _ _ _))
  apply sum_congr_bounded
  ipra_enter [hl] with [ha]
  rw [inst2_dB]
  ipra_rw [body_value,fst_pair,snd_pair,transpose_at]
  unfold term
  ipra_rw [along_zero,zero_add,along_axis _ _ _ _ _ ha]

theorem select_second (B : Basis) (j y : PTm n) (hh : Γ ⊢[PRAAx] lt h f)
    (ha : Γ ⊢[PRAAx] lt a (succ i)) :
    Γ ⊢[PRAAx] cross B zero axis i f j y (pairT h a) ≐
      inst2 (slice B.first) a (pairT h (pairT j y)) := by
  refine .eqTrans ?_ (sum_delta (SpreadNeighborMatrix.transpose (slice B.first)) hh |>.eqTrans
    (transpose_at _ _ _ _))
  apply sum_congr_bounded
  ipra_enter [hl] with [ha]
  rw [inst2_dB]
  ipra_rw [body_value,fst_pair,snd_pair,transpose_at]
  unfold term
  ipra_rw [along_zero,add_zero,along_axis _ _ _ _ _ ha]

def component (B U : Basis) (i f N D y h a : PTm n) :=
  let x := pairT a (pairT h y)
  let z := pairT h a
  matchesAll U.first B.first axis i f N D y x z ⋏
    matchesAll U.second B.first zero i f N D y x z ⋏
    matchesAll U.first B.second zero i f N D y x z ⋏
    matchesAll U.second B.second axis i f N D y x z

def localRows (B U : Basis) (i f N D y h : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift i)) ⟶ component B U (Syn.shift i) (Syn.shift f)
    (Syn.shift N) (Syn.shift D) (Syn.shift y) (Syn.shift h) (var 0))

def right (B U : Basis) (i f N D y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶ localRows B U (Syn.shift i) (Syn.shift f)
    (Syn.shift N) (Syn.shift D) (Syn.shift y) (var 0))

ipra_subst component [subst_matchesAll]
ipra_subst localRows [Syn.subst_shift,Syn.shift_subst,subst_component]
ipra_subst right [Syn.subst_shift,Syn.shift_subst,subst_localRows]

variable {B U : Basis} {N D y : PTm n}

theorem read (j : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (g : Γ ⊢[PRAAx] component B U i f N D y h a)
    (hh : Γ ⊢[PRAAx] lt h f) (ha : Γ ⊢[PRAAx] lt a (succ i)) :
    let x := pairT a (pairT h y)
    let z := pairT h (pairT j y)
    let u := data i f j y
    Γ ⊢[PRAAx] (rem (inner B.first (gram U) N x u) D ≐ rem (inst2 (slice U.second) a z) D) ⋏
      (rem (inner B.second (gram U) N x u) D ≐ rem (inst2 (slice U.first) a z) D) := by
  intro x z u
  ipra_obtain ⟨r,s,t,v⟩ := g
  refine .andI ((congrAp2 remF (flip _ _ _ _ _) (.eqRefl _)).eqTrans ?_)
    ((congrAp2 remF (flip _ _ _ _ _) (.eqRefl _)).eqTrans ?_)
  · exact (evaluate (B := U) j hD r s).eqTrans (congrAp2 remF (select_first U j y hh ha) (.eqRefl _))
  · exact (evaluate (B := U) j hD t v).eqTrans (congrAp2 remF (select_second U j y hh ha) (.eqRefl _))

theorem component_at (g : Γ ⊢[PRAAx] right B U i f N D y)
    (hh : Γ ⊢[PRAAx] lt h f) (ha : Γ ⊢[PRAAx] lt a (succ i)) :
    Γ ⊢[PRAAx] component B U i f N D y h a := by
  have v : Γ ⊢[PRAAx] localRows B U i f N D y h := by
    ipra_elim g at h with [hh] using [subst_localRows]
  ipra_elim v at a with [ha] using [subst_component]

theorem images (j : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (g : Γ ⊢[PRAAx] right B U i f N D y) :
    Γ ⊢[PRAAx] matchesAll B.first (gram U) (slice U.second) i f N D y (data i f j y) (pairT j y) ⋏
      matchesAll B.second (gram U) (slice U.first) i f N D y (data i f j y) (pairT j y) := by
  refine .andI ?_ ?_
  all_goals
    ipra_enter [hh,ha] with [hD,g] using [subst_data,subst_inner,subst_right]
    have e := read (Syn.shift (Syn.shift j)) hD (component_at g hh ha) hh ha
  · exact e.andE₁
  · exact e.andE₂

#print axioms images

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitInverse
