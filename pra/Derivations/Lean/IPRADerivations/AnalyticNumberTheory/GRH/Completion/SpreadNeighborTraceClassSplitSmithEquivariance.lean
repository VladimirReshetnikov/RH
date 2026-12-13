import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithReciprocal

/-! Equivariance of the existing division-free Hensel iteration.
The normalized defect AE acts on the source. Each correction and
each new defect is built from compositions, scales and differences. -/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same chain flip pre post assoc)
variable {n : ℕ} {Γ : List (Fm PTm n)} {N X Y Z A B E F G H c : PTm n}
open SpreadCodedHenselLift (henselF henselE henselC henselF_succ henselE_succ henselF_zero henselE_zero
  subst_henselF subst_henselE henselCorrect henselNextDefect)
open SpreadCodedHermitianNewton (quad cubic)

theorem intertwine_step (c : PTm n) (hx : Γ ⊢[PRAAx] canonicalCells X N N)
    (ha : Γ ⊢[PRAAx] intertwines X A Y N)
    (hf : Γ ⊢[PRAAx] intertwines Z F X N)
    (he : Γ ⊢[PRAAx] intertwines Y E X N) :
    Γ ⊢[PRAAx] intertwines Z (henselCorrect A E F c N) X N ⋏
      intertwines Y (henselNextDefect A E c N) X N := by
  have q := intertwine_mul he (intertwine_mul ha he)
  have r := intertwine_mul he (intertwine_mul ha q)
  exact .andI (intertwine_mul hf (intertwine_sub (intertwine_id hx)
      (intertwine_scale _ (intertwine_mul ha he))))
    (intertwine_sub (intertwine_scale _ r) (intertwine_scale _ q))

theorem intertwine_eq (e : Γ ⊢[PRAAx] B ≐ A)
    (a : Γ ⊢[PRAAx] intertwines X A Y N) :
    Γ ⊢[PRAAx] intertwines X B Y N := by
  ipra_rw [e] using [subst_intertwines]
  exact a

theorem intertwine_hensel (c r : PTm n) (hx : Γ ⊢[PRAAx] canonicalCells X N N)
    (ha : Γ ⊢[PRAAx] intertwines X A Y N)
    (hf : Γ ⊢[PRAAx] intertwines Z F X N)
    (he : Γ ⊢[PRAAx] intertwines Y E X N) :
    Γ ⊢[PRAAx] intertwines Z (henselF A F E c N r) X N ⋏
      intertwines Y (henselE A F E c N r) X N := by
  ipra_induct r using [subst_intertwines, subst_henselF, subst_henselE]
  · ipra_rw [henselF_zero, henselE_zero] using [subst_intertwines]
    exact .andI hf he
  · ipra_step [ih] with [hx,ha] using [subst_canonicalCells, subst_intertwines,
      subst_henselF, subst_henselE]
    have u := intertwine_step (henselC (Syn.shift A) (Syn.shift F) (Syn.shift E) (Syn.shift c)
      (Syn.shift N) (var 0)) hx ha ih.andE₁ ih.andE₂
    exact .andI (intertwine_eq (henselF_succ _ _ _ _ _ _) u.andE₁)
      (intertwine_eq (henselE_succ _ _ _ _ _ _) u.andE₂)

#print axioms intertwine_step
#print axioms intertwine_hensel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
