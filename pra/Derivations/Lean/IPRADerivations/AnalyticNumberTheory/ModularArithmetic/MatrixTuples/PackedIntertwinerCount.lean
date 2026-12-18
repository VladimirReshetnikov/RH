import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCandidates
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTranspose

/-! # Counting rectangular intertwiners

The ordinary count uses column-major m by d words. Reading the same
interval as d by m words and transposing gives a permutation, with
the reverse transpose as its inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d i : PTm n}

def homData (p m d S B : PTm n) := pairT (shape p m d) (pairT S B)

def homTest : PTm 2 :=
  let a := fstT (var 1)
  let p := fstT a
  let m := fstT (sndT a)
  let d := sndT (sndT a)
  let b := sndT (var 1)
  eqb (mul p m m d (fstT b) (var 0)) (mul p m d d (var 0) (sndT b))

def homCount (p m d S B : PTm n) := ap2 (sumF homTest) (size p m d) (homData p m d S B)

def readTranspose : PTm 2 :=
  transpose (fstT (var 1)) (sndT (sndT (var 1))) (fstT (sndT (var 1))) (var 0)

def writeTranspose : PTm 2 :=
  transpose (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

ipra_subst homData [subst_shape]
ipra_subst homCount [subst_size,subst_homData]

theorem homTest_at (p m d S B i : PTm n) :
    Γ ⊢[PRAAx] inst2 homTest i (homData p m d S B) ≐ eqb (mul p m m d S i) (mul p m d d i B) := by
  unfold homData shape
  ipra_eval [homTest,subst_eqb,subst_mul]

theorem readTranspose_at (p m d i : PTm n) :
    Γ ⊢[PRAAx] inst2 readTranspose i (shape p m d) ≐ transpose p d m i := by
  unfold shape
  ipra_eval [readTranspose,subst_transpose]

theorem writeTranspose_at (p m d i : PTm n) :
    Γ ⊢[PRAAx] inst2 writeTranspose i (shape p m d) ≐ transpose p m d i := by
  unfold shape
  ipra_eval [writeTranspose,subst_transpose]

theorem transpose_pair (hp : Γ ⊢[PRAAx] le one p) (hi : Γ ⊢[PRAAx] lt i (size p m d)) :
    Γ ⊢[PRAAx] lt (inst2 readTranspose i (shape p m d)) (size p m d) ⋏
      inst2 writeTranspose (inst2 readTranspose i (shape p m d)) (shape p m d) ≐ i := by
  have e := readTranspose_at (Γ := Γ) p m d i
  refine .andI (lt_congr e.eqSymm (.eqRefl _) (transpose_lt _ _ _ hp)) ?_
  exact (congrInst2 _ e (.eqRefl _)).eqTrans ((writeTranspose_at _ _ _ _).eqTrans
    (transpose_transpose hp (lt_congr (.eqRefl _) (transpose_size _ _ _) hi)))

theorem transpose_permutation (m d : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] embeds readTranspose writeTranspose (size p m d) (size p m d) (shape p m d) := by
  unfold embeds
  ipra_enter [hi] with [hp] using [subst_size,subst_shape,subst_inst2]
  exact transpose_pair hp hi

#print axioms homTest_at
#print axioms transpose_permutation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
