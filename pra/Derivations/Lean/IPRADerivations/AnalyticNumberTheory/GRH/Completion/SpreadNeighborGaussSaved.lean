import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussContraction

/-! A factorization of the residual identity through r coordinates
will encode the polar radical. R computes the retained coordinates.
S reconstructs ambient coordinates from them. A row of V is a
probe word in the original d-dimensional residue box. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Program where
  R : PTm 3
  S : PTm 3
  V : PTm 2

namespace Program

def takeBody (P : Program) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  digit (fstT a) (sndT a) (var 0)*inst3 P.R (fstT b) (var 0) (sndT b)

def take (P : Program) (q d h t x : PTm n) :=
  ap2 (sumF P.takeBody) d (pairT (pairT q h) (pairT t x))

def matrixBody (P : Program) : PTm 2 :=
  let a := fstT (var 1)
  let x := sndT (var 1)
  inst3 P.S (fstT a) (var 0) x * inst3 P.R (var 0) (sndT a) x

def matrix (P : Program) (r i j x : PTm n) :=
  ap2 (sumF P.matrixBody) r (pairT (pairT i j) x)

def frame (q h i x : PTm n) := pairT (pairT q h) (pairT i x)

def expansion (P : Program) : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  inst3 P.S (fstT b) (var 0) (sndT b) *
    (digit (fstT a) (sndT a) (var 1)*inst3 P.R (var 0) (var 1) (sndT b))

def restore (P : Program) (q d r h i x : PTm n) :=
  ap2 (sumF (oB P.expansion)) r (pairT d (frame q h i x))

ipra_subst take
ipra_subst matrix
ipra_subst frame
ipra_subst restore [subst_frame]

theorem take_at (P : Program) (q h t x j : PTm n) :
    Γ ⊢[PRAAx] inst2 P.takeBody j (pairT (pairT q h) (pairT t x)) ≐
      digit q h j*inst3 P.R t j x := by
  ipra_eval [takeBody,subst_digit]
  have e := snd_pair (Γ := Γ) (pairT q h) (pairT t x)
  exact congrMul (.eqRefl _) (congrInst3 P.R ((congrFst e).eqTrans (fst_pair _ _))
    (.eqRefl _) ((congrSnd e).eqTrans (snd_pair _ _)))

theorem matrix_at (P : Program) (i j t x : PTm n) :
    Γ ⊢[PRAAx] inst2 P.matrixBody t (pairT (pairT i j) x) ≐ inst3 P.S i t x*inst3 P.R t j x := by
  ipra_eval [matrixBody]
  have e := fst_pair (Γ := Γ) (pairT i j) x
  exact congrMul
    (congrInst3 P.S ((congrFst e).eqTrans (fst_pair _ _)) (.eqRefl _) (snd_pair _ _))
    (congrInst3 P.R (.eqRefl _) ((congrSnd e).eqTrans (snd_pair _ _)) (snd_pair _ _))

theorem expansion_at (P : Program) (q h i x j t : PTm n) :
    Γ ⊢[PRAAx] inst3 P.expansion t j (frame q h i x) ≐
      inst3 P.S i t x*(digit q h j*inst3 P.R t j x) := by
  ipra_eval [expansion,frame,subst_digit]
  have e := snd_pair (Γ := Γ) (pairT q h) (pairT i x)
  have z := (congrSnd e).eqTrans (snd_pair _ _)
  exact congrMul (congrInst3 P.S ((congrFst e).eqTrans (fst_pair _ _)) (.eqRefl _) z)
    (congrMul (.eqRefl _) (congrInst3 P.R (.eqRefl _) (.eqRefl _) z))

theorem saved_at (P : Program) (q d h i x t : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB P.expansion) t (pairT d (frame q h i x)) ≐
      inst3 P.S i t x*P.take q d h t x := by
  refine (oB_at _ _ _ _).eqTrans ?_
  apply sum_scale_bounded
  ipra_enter [_hj] using [subst_frame]
  rw [inst2_rowB]
  ipra_rw [fst_pair,snd_pair,expansion_at,take_at]

theorem ambient_at (P : Program) (q r h i x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB P.expansion) j (pairT r (frame q h i x)) ≐
      digit q h j*P.matrix r i j x := by
  refine (pB_at _ _ _ _).eqTrans ?_
  apply sum_scale_bounded
  ipra_enter [_ht] using [subst_frame,subst_digit]
  rw [inst2_colB]
  ipra_rw [fst_pair,snd_pair,expansion_at,matrix_at]
  ipra_ring

end Program

#print axioms Program.saved_at

#print axioms Program.ambient_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
