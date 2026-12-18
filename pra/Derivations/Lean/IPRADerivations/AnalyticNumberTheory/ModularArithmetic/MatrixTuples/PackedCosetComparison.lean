import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLiftCount
import IPRADerivations.Combinatorics.FrameMoments.LiftHistory

/-! # Counting the next kernel by its last coefficient

The candidate index packs the free upper component first and the
coefficients of its lower component next. The last coefficient is
therefore the most significant digit. A zero digit gives the old
kernel. The other digits are compared with the representative coset
by changes of variables on the old interval. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Combinatorics.FiniteRetraction
  (firstBlock otherBlocks translates subst_firstBlock subst_otherBlocks subst_translates
   uniform_blocks fiber_cases)
open LeanProofs.IPRA.Combinatorics.FrameMoments (height increase)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p m d t Q j y X u v : PTm n} {A V W C P D G F : PTm 2}

def trials (p m d t X j y : PTm n) := dims p m d t (pairT X (pairT j y))

def comparison (A V W C P D G F : PTm 2) (p m d t Q j y X u v : PTm n) :=
  let N := size p m d * pw Q j
  let f := trial false A V C
  let g := trial false A W C
  let a := trials p m d t X j y
  let b := trials p m d t X (succ j) y
  firstBlock f f N a b ⋏
  otherBlocks g f P D N Q a b (pairT X (pairT j u)) ⋏
  translates g f G F N a a (pairT X (pairT j v))

ipra_subst trials [subst_dims]
ipra_subst comparison [subst_firstBlock,subst_otherBlocks,subst_translates,subst_trials,subst_size]

theorem kernel_at (A V C : PTm 2) (p m d t Q j X y : PTm n) :
    Γ ⊢[PRAAx] height (lifts A V C) j (liftData p m d t Q y) X ≐
      ap2 (sumF (trial false A V C)) (size p m d * pw Q j) (trials p m d t X j y) :=
  lifts_at A V C p m d t Q j X y

theorem representative_count (h : Γ ⊢[PRAAx] comparison A V W C P D G F p m d t Q j y X u v) :
    Γ ⊢[PRAAx] (height (lifts A W C) j (liftData p m d t Q y) X ≐ zero) ⋎
      (height (lifts A W C) j (liftData p m d t Q y) X ≐
       height (lifts A V C) j (liftData p m d t Q y) X) := by
  ipra_cases (fiber_cases h.andE₂.andE₂) as [empty,full]
  · exact .orI₁ ((kernel_at _ _ _ _ _ _ _ _ _ _ _).eqTrans empty)
  exact .orI₂ ((kernel_at _ _ _ _ _ _ _ _ _ _ _).eqTrans
    (full.eqTrans (kernel_at _ _ _ _ _ _ _ _ _ _ _).eqSymm))

theorem kernel_next (hq : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] comparison A V W C P D G F p m d t Q j y X u v) :
    Γ ⊢[PRAAx] height (lifts A V C) (succ j) (liftData p m d t Q y) X ≐
      height (lifts A V C) j (liftData p m d t Q y) X +
      monus Q one * height (lifts A W C) j (liftData p m d t Q y) X := by
  have e := (congrMul (.eqRefl (size p m d)) (pw_succ (Γ := Γ) Q j)).eqTrans
    (IPRA.mul_assoc _ _ _).eqSymm
  refine (kernel_at _ _ _ _ _ _ _ _ _ _ _).eqTrans ((congrAp2 _ e (.eqRefl _)).eqTrans ?_)
  exact (uniform_blocks hq h.andE₁ h.andE₂.andE₁).eqTrans
    (congrAdd (kernel_at _ _ _ _ _ _ _ _ _ _ _).eqSymm
      (congrMul (.eqRefl _) (kernel_at _ _ _ _ _ _ _ _ _ _ _).eqSymm))

theorem kernel_increase (hq : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] comparison A V W C P D G F p m d t Q j y X u v) :
    Γ ⊢[PRAAx] increase Q (height (lifts A V C) j (liftData p m d t Q y) X)
      (height (lifts A V C) (succ j) (liftData p m d t Q y) X)
      (height (lifts A W C) j (liftData p m d t Q y) X) :=
  .andI (representative_count h) (kernel_next hq h)

#print axioms kernel_increase

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
