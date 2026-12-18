import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCosetAlgebra

/-! # Candidate matrices with the coefficient word at the high end

An index below B Q^j is a d by (m+j) residue matrix. Its first m
columns encode the transpose of the upper component. Each additional
column holds one coefficient. Subtracting a fixed candidate permutes
this entire interval, including the zero-width case. -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d j i : PTm n}

def candidates (p m d j : PTm n) := size p m d * pw (pw p d) j

def shape (p m d : PTm n) := pairT p (pairT m d)

def subtract : PTm 2 :=
  let a := sndT (sndT (var 1))
  let s := sndT a
  sub (fstT s) (sndT (sndT s)) (fstT (sndT s) + fstT a) (var 0) (fstT (var 1))

def restore : PTm 2 :=
  let a := sndT (sndT (var 1))
  let s := sndT a
  add (fstT s) (sndT (sndT s)) (fstT (sndT s) + fstT a) (fstT (var 1)) (var 0)

def pivotData (p m d j X a : PTm n) := pairT a (pairT X (pairT j (shape p m d)))

ipra_subst candidates [subst_size]
ipra_subst shape
ipra_subst pivotData [subst_shape]

theorem transpose_size (p m d : PTm n) :
    Γ ⊢[PRAAx] size p m d ≐ size p d m :=
  (size_eq _ _ _).eqTrans (pw_pow _ _ _).eqSymm

theorem candidates_eq (p m d j : PTm n) :
    Γ ⊢[PRAAx] candidates p m d j ≐ size p d (m+j) :=
  (congrMul (transpose_size _ _ _) (.eqRefl _)).eqTrans (pw_add _ _ _).eqSymm

theorem candidate_lt (hi : Γ ⊢[PRAAx] lt i (candidates p m d j)) :
    Γ ⊢[PRAAx] lt i (size p d (m+j)) := lt_congr (.eqRefl _) (candidates_eq _ _ _ _) hi

theorem subtract_at (p m d j X a i : PTm n) :
    Γ ⊢[PRAAx] inst2 subtract i (pivotData p m d j X a) ≐ sub p d (m+j) i a := by
  unfold pivotData shape
  ipra_eval [subtract,subst_sub]

theorem restore_at (p m d j X a i : PTm n) :
    Γ ⊢[PRAAx] inst2 restore i (pivotData p m d j X a) ≐ add p d (m+j) a i := by
  unfold pivotData shape
  ipra_eval [restore,subst_add]

theorem translate_lt (a : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (sub p d (m+j) i a) (candidates p m d j) :=
  lt_congr (.eqRefl _) (candidates_eq _ _ _ _).eqSymm (sub_lt _ _ _ _ hp)

theorem pivot_spec (X a : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i (candidates p m d j)) :
    let y := pivotData p m d j X a
    Γ ⊢[PRAAx] lt (inst2 subtract i y) (candidates p m d j) ⋏
      inst2 restore (inst2 subtract i y) y ≐ i := by
  have e := subtract_at (Γ := Γ) p m d j X a i
  refine .andI (lt_congr e.eqSymm (.eqRefl _) (translate_lt a hp)) ?_
  exact (congrInst2 restore e (.eqRefl _)).eqTrans
    ((restore_at _ _ _ _ _ _ _).eqTrans (add_sub_left a hp (candidate_lt hi)))

theorem pivot_permutation (m d j X a : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] embeds subtract restore (candidates p m d j) (candidates p m d j)
      (pivotData p m d j X a) := by
  unfold embeds
  ipra_enter [hi] with [hp] using [subst_pivotData,subst_candidates]
  exact pivot_spec _ _ hp hi

#print axioms candidates_eq
#print axioms pivot_permutation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
