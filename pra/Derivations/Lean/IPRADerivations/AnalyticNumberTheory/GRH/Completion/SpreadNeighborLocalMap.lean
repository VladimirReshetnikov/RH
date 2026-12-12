import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborAdjunction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCongruence

/-! Local readback of the two components of a cleared isometry.

In dual split bases write B for its first matrix and Aᵗ for its
second matrix. The equation A B = p² I reduces to the orthogonality
of the rows of A and the columns of B. The forward neighbor
requires the columns of A to belong to the line of the mark. These
matrix facts imply the reverse tests for every image (B u, Aᵗw),
also when the chosen readers return noncanonical representatives.
-/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborLocalMap

open_ipra
open SpreadNeighborCongruence (Split place)
open SpreadNeighborPlaces (multiple subst_multiple)
open SpreadNeighborKernel (annihilates dot body_at)
open SpreadNeighborRebase (input subst_input image image_cyclic)
open SpreadNeighborAdjunction (orthogonal subst_orthogonal zero_image)
open SpreadNeighborGenerator (position inside)
open SpreadNeighborMatrix (transpose columns subst_columns)
open SpreadNeighborNormalize (two_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Maps where
  positive : PTm 2
  factor : PTm 2
  first : PTm 2
  second : PTm 2

def compatible (D : Split) (S : Maps) (p i z : PTm n) :=
  columns D.matrix D.generator S.factor p i z z ⋏
    Fm.all (lt (var 0) (succ (Syn.shift i)) ⟶ orthogonal (transpose D.matrix)
      S.positive (Syn.shift p) (Syn.shift i) (pairT (var 0) (Syn.shift z)) (Syn.shift z))

def hits (D : Split) (S : Maps) (p i z y : PTm n) :=
  let h := input i z (pairT z y)
  multiple (image (transpose S.positive) S.first) D.first p i h y one ⋏
    multiple (image D.matrix S.second) D.second p i h y one

ipra_subst compatible [Syn.subst_shift,Syn.shift_subst,subst_columns,subst_orthogonal]
ipra_subst hits [subst_input,subst_multiple]

theorem symmetry {u v : PTm 2} {p i x y : PTm n} (h : Γ ⊢[PRAAx] annihilates u v p i x y) :
    Γ ⊢[PRAAx] annihilates v u p i y x := by
  refine (congrAp2 remF ?_ (.eqRefl _)).eqTrans h
  apply sum_congr_bounded
  ipra_enter [ht]
  ipra_rw [body_at v u,body_at u v,mul_comm]

theorem change {u v w : PTm 2} {p i x y z a : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] annihilates u v p i x y) (g : Γ ⊢[PRAAx] multiple v w p i y z a) :
    Γ ⊢[PRAAx] annihilates u w p i x z :=
  symmetry (SpreadNeighborSplit.vanishes _ _ _ _ _ _ _ _ _ hp g (symmetry h))

theorem reverse {D : Split} {S : Maps} {p i l x y : PTm n}
    (hp : Γ ⊢[PRAAx] Primes.prime p) (a : Γ ⊢[PRAAx] compatible D S p i (pairT l x))
    (b : Γ ⊢[PRAAx] hits D S p i (pairT l x) (pairT l y)) :
    Γ ⊢[PRAAx] place D p i l x y := by
  let z := pairT l x
  let t := pairT l y
  let j := position D.generator p i z
  have pos := inside (Γ := Γ) D.generator p i z
  have row : Γ ⊢[PRAAx] orthogonal (transpose D.matrix) S.positive p i (pairT j z) z := by
    have r := a.andE₂
    ipra_elim r at j with [pos] using [subst_orthogonal]
  have first := change hp.andE₁ (zero_image _ _ S.first _ _ _ _ (pairT z t) hp.andE₁ row) b.andE₁
  have s := image_cyclic D.matrix D.generator S.factor S.second p i z z (pairT z t) hp a.andE₁
  have second := SpreadNeighborRecovery.compose _ _ _ _ _ _ _ _ _ _ hp.andE₁ s b.andE₂
  exact SpreadNeighborSplit.to_dual _ _ _ _ _ _ _ _ _ hp.andE₁ (.andI second first)

#print axioms reverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborLocalMap
