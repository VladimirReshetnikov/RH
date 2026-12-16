import IPRADerivations.Analysis.LinearAlgebra.Gram.SignedDot
import IPRADerivations.Combinatorics.WeightedTests.SpreadGramPermutationEquality
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueKernel

/-! # Sum functions of a relative index

Each row is a permutation. In the signed comparison the debit
appears in both orders, so the double sum charges it twice. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueReindex

open_ipra
open HeckeColengthFiniteInvolution (boundedLeftInverse subst_boundedLeftInverse)
open SpreadGramPermutation (reindex_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def translations (p inv : PTm 2) (G u : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    boundedLeftInverse p inv (Syn.shift G) (pairT (var 0) (Syn.shift u)))

ipra_subst translations [Syn.subst_shift,Syn.shift_subst]

def move (p f : PTm 2) (g h z : PTm n) : PTm n :=
  inst2 f (inst2 p h (pairT g (fstT z))) (sndT z)

ipra_subst move

def table (p f : PTm 2) : PTm 3 := move p f (var 0) (var 1) (var 2)

def both (p f : PTm 2) : PTm 3 := table p f + move p f (var 1) (var 0) (var 2)

def form (p a b : PTm 2) : ZB3 := ⟨table p a,both p b⟩

theorem table_at (p f : PTm 2) (g h z : PTm n) :
    inst3 (table p f) g h z = move p f g h z := by
  change Syn.subst ![g,h,z] (table p f) = _
  simp only [table,subst_move,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem both_at (p f : PTm 2) (g h z : PTm n) :
    inst3 (both p f) g h z = move p f g h z + move p f h g z := by
  change Syn.subst ![g,h,z] (both p f) = _
  simp only [both,table,subst_move,PTm.subst_add,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem form_at (p a b : PTm 2) (g h u y : PTm n) :
    let s := inst2 p h (pairT g u)
    let t := inst2 p g (pairT h u)
    ZT.toZ Γ (FiniteGramEnergy.entry (form p a b) g h (pairT u y)) =
      ZT.toZ Γ ⟨inst2 a s y,inst2 b s y + inst2 b t y⟩ := by
  dsimp only [form,FiniteGramEnergy.entry]
  rw [table_at,both_at]
  apply ZT.toZ_eq
  unfold ZT.eq move
  ipra_rw [fst_pair _ _,snd_pair _ _]

private theorem row_eq (p inv f : PTm 2) (G g u y : PTm n)
    (h : Γ ⊢[PRAAx] boundedLeftInverse p inv G (pairT g u)) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB (table p f))) G (pairT g (pairT u y)) ≐ ap2 (sumF f) G y := by
  refine reindex_eq _ f p inv _ _ _ _ h ?_
  ipra_enter [_hi]
  rw [inst2_rowB,table_at]
  unfold move
  ipra_rw [fst_pair _ _,snd_pair _ _,fst_pair _ _,snd_pair _ _]

theorem rows (p inv f : PTm 2) (G u y : PTm n)
    (perm : Γ ⊢[PRAAx] translations p inv G u) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (table p f))) G (pairT G (pairT u y)) ≐ G*ap2 (sumF f) G y := by
  refine Prf.eqTrans ?_ (sum_const_param _ _)
  apply sum_congr_bounded
  ipra_enter [hg]
  exact (oB_at _ _ _ _).eqTrans (row_eq p inv f _ _ _ _ (perm.allOpen.wk.impE hg))

private theorem splitAt (p f : PTm 2) (H y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB (both p f))) H y ≐
      ap2 (sumF (rowB (table p f))) H y+ap2 (sumF (colB (table p f))) H y := by
  ipra_sum_lin on H [_hh]
  rw [inst2_rowB,inst2_rowB,inst2_colB,both_at,table_at,table_at]
  exact .eqRefl _

private theorem split (p f : PTm 2) (G H z : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (both p f))) G (pairT H z) ≐
      ap2 (sumF (oB (table p f))) G (pairT H z)+ap2 (sumF (pB (table p f))) G (pairT H z) := by
  ipra_sum_lin on G [_hg]
  ipra_rw [oB_at _ _ _ _,oB_at _ _ _ _,pB_at _ _ _ _]
  exact splitAt p f _ _

theorem symmetric (p f : PTm 2) (G z : PTm n) :
    let T := table p f
    let S := ap2 (sumF (oB T)) G (pairT G z)
    Γ ⊢[PRAAx] ap2 (sumF (oB (both p f))) G (pairT G z) ≐ S+S :=
  (split p f G G z).eqTrans (congrAdd (.eqRefl _) (fubini (table p f) G G z).eqSymm)

theorem cancel_rows (p inv a b : PTm 2) (G u z : PTm n)
    (hG : Γ ⊢[PRAAx] le one G) (perm : Γ ⊢[PRAAx] translations p inv G u)
    (h : Γ ⊢[PRAAx] le (ap2 (sumF (oB (both p b))) G (pairT G (pairT u z)))
      (ap2 (sumF (oB (table p a))) G (pairT G (pairT u z)))) :
    Γ ⊢[PRAAx] le (ap2 (sumF b) G z + ap2 (sumF b) G z) (ap2 (sumF a) G z) := by
  apply Common.mul_cancel_le hG
  have eq := rows p inv b G u z perm
  exact le_congr ((symmetric p b _ _).eqTrans ((congrAdd eq eq).eqTrans (by ipra_ring)))
    (rows _ _ _ _ _ _ perm) h

#print axioms cancel_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueReindex
