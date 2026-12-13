import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithUnitBox
import IPRADerivations.Foundations.FilteredEnumeration

/-! Count the automorphisms preserving both traces at the base tower
by testing a single residual equation on the five-symbol grid.
The resulting list contains each map exactly once up to cell equality. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same chain flip subst_same)
open SpreadNeighborSplitChart (halfRank residual)
open SpreadNeighborSplitWeak (width)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedKroneckerDeterminant (integerCells subst_kron)
open SpreadCodedCyclotomicGramInverse (towerLattice)
open SpreadCodedHermitianNewton (pull_congr)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (rank sel eqK equalizer_incl equalizer_factor equalizer_unique)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N X Y A B i j : PTm n}

def unitTest : PTm 2 :=
  let G := fstT (var 1)
  let W := sndT (var 1)
  sameBit (pull G (grid two W (var 0)) W) G W W

theorem unit_test (G W w : PTm n) :
    Γ ⊢[PRAAx] inst2 unitTest w (pairT G W) ≐
      sameBit (pull G (grid two W w) W) G W W := by
  ipra_eval [unitTest,subst_sameBit,subst_pull,subst_grid]

def unitCount (s e : PTm n) :=
  rank (eqK unitTest one) (capacity two (halfRank s e)) (pairT (residual s e) (halfRank s e))

def unitIndex (s e X : PTm n) :=
  rank (eqK unitTest one) (unitWord s e X) (pairT (residual s e) (halfRank s e))

def keptUnit (s e i : PTm n) :=
  sel (eqK unitTest one) i (capacity two (halfRank s e)) (pairT (residual s e) (halfRank s e))

def unitAt (s e i : PTm n) := candidateUnit s e (keptUnit s e i)

def stabilizes (s e X : PTm n) :=
  let N := width s e
  integerCells X N ⋏ same (pull (towerLattice s e) X N) (towerLattice s e) N N ⋏
    same (pull (basePartner s e) X N) (basePartner s e) N N

theorem unit_sound (s e : PTm n) (h : Γ ⊢[PRAAx] lt i (unitCount s e)) :
    Γ ⊢[PRAAx] stabilizes s e (unitAt s e i) := by
  have a := (equalizer_incl unitTest one h).andE₂
  simp only [inst2,one,PTm.subst_succ,PTm.subst_zero] at a
  exact doubled_lift s e (grid_integer _ _ _) (same_of_sameBit
    ((unit_test _ _ _).eqSymm.eqTrans a))

theorem unit_complete (s e : PTm n) (x : Γ ⊢[PRAAx] stabilizes s e X) :
    Γ ⊢[PRAAx] lt (unitIndex s e X) (unitCount s e) ⋏
      same (unitAt s e (unitIndex s e X)) X (width s e) (width s e) := by
  dsimp only [stabilizes] at x
  ipra_rcases x as ⟨a,b,d⟩
  let W := halfRank s e
  let G := residual s e
  let w := unitWord s e X
  have y := residual_isometry s e a b d
  have t := unpack y.andE₁ (unit_box s e b a)
  have l : Γ ⊢[PRAAx] lt w (capacity two W) := pack_lt _ _ _
  have r : Γ ⊢[PRAAx] inst2 unitTest w (pairT G W) ≐ one :=
    (unit_test _ _ _).eqTrans (sameBit_of_same
      (chain (pull_congr (same_refl G W W) t) y.andE₂))
  have u := equalizer_factor unitTest one l (p := pairT G W) (by
    simpa only [inst2,one,PTm.subst_succ,PTm.subst_zero] using r)
  refine .andI u.andE₁ ?_
  unfold unitAt keptUnit unitIndex candidateUnit
  ipra_rw [u.andE₂] using [subst_same,doubled,subst_kron,subst_grid]
  exact unit_recover s e a b d

theorem unit_unique (s e : PTm n) (h : Γ ⊢[PRAAx] lt i (unitCount s e))
    (g : Γ ⊢[PRAAx] lt j (unitCount s e))
    (f : Γ ⊢[PRAAx] same (unitAt s e i) (unitAt s e j) (width s e) (width s e)) :
    Γ ⊢[PRAAx] i ≐ j := by
  have p := doubled_injective (grid_integer _ _ _) (grid_integer _ _ _) f
  have u := grid_unique (half_pos s e) (equalizer_incl unitTest one h).andE₁
    (equalizer_incl unitTest one g).andE₁ p
  exact (equalizer_unique unitTest one h u).eqTrans
    (equalizer_unique unitTest one g (.eqRefl _)).eqSymm

#print axioms unit_test
#print axioms unit_sound
#print axioms unit_complete
#print axioms unit_unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
