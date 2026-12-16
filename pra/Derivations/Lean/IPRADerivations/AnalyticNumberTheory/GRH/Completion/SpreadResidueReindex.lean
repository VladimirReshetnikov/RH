import IPRADerivations.Combinatorics.WeightedTests.SpreadRelativeSums
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTensorEnergy

/-! Reduction of an integer Gram sum to one orbit sum. Only the
left translations need inverses. The transpose has the same total
as the original matrix by finite Fubini. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueReindex

open_ipra
open SpreadPositiveGram (pairing witness nonnegative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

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

theorem cancel (p inv a b : PTm 2) (A B : ZB3) (G L K u x y z : PTm n)
    (hG : Γ ⊢[PRAAx] le one G) (hL : Γ ⊢[PRAAx] le one L)
    (perm : Γ ⊢[PRAAx] translations p inv G u)
    (e : Γ ⊢[PRAAx] pairing A B (form p a b) G L K x y (pairT u z)) :
    Γ ⊢[PRAAx] le (ap2 (sumF b) G z + ap2 (sumF b) G z) (ap2 (sumF a) G z) := by
  have h := nonnegative _ _ _ _ _ _ _ _ _ hG hL e
  rw [ZB.toZ_sum] at h
  dsimp only [ZB3.rows,form] at h
  rw [natEq (rows p inv a _ _ _ perm),natEq (symmetric p b G _),Q.mk_add,map_add,
    natEq (rows p inv b _ _ _ perm)] at h
  apply Common.mul_cancel_le hG
  refine le_of_eq_add (d := witness A B G L K x y) ?_
  apply deriveNat
  simp only [Q.mk_add,Q.mk_mul,map_add,map_mul] at h ⊢
  rw [h]
  ring

#print axioms cancel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueReindex
