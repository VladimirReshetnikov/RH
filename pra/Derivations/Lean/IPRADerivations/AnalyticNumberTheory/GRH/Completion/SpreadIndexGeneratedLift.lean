import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGeneratedLattice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexRegularFrame

/-! # Local source tests before selecting a regular basis

At every prime the same integral map recovers the local target
coordinates from the raw columns. The level restriction, exceptional
lattice and ordinary integrality test can all use those columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalCyclicAction (controlledBy preimage_of_control generated_of_control integral_of_control)
open RationalDivision (reciprocal)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (rank_dimensions)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (identityMat)
open RationalPermutationMatrix (control_at_primes)
open RationalProjectedEnergy.Regular (Span)
open SpreadColumnBasis (listInputs scalarMoves scalarTest)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem checks_of_control {I : Index n} {L : LevelMap n} {A : Augmentation n}
    {p H V G Y F T m l s d f : PTm n}
    (h : Γ ⊢[PRAAx] controlledBy p H V m G Y l s)
    (test : Γ ⊢[PRAAx] checks I L A p G Y F T l s d f) :
    Γ ⊢[PRAAx] checks I L A p H V F T m s d f := by
  unfold checks at test ⊢
  refine .andI ?_ ?_
  · ipra_enter [level] with [h,test]
    have x := test.andE₁.impE level
    exact .andI x.andE₁ (preimage_of_control h x.andE₂)
  ipra_enter [off] with [h,test]
  have x := test.andE₂.impE off
  refine .andI ?_ ?_
  · ipra_enter [bad] with [h,x]
    ipra_rcases x.andE₁.impE bad as ⟨int,price,gen⟩
    exact .andI int (.andI price (generated_of_control h gen))
  ipra_enter [good] with [h,x]
  exact integral_of_control h (x.andE₂.impE good)

namespace LocalLift

variable (a : LocalLift (n+1)) {I : Index n} {S q c Y X k f J z B b Z s m : PTm n}

def rawTests (I : Index n) (S q c Y X k f J z B b Z m s : PTm n) :=
  let p := var 0
  let T := scalarMoves (Syn.shift S) (Syn.shift q) (Syn.shift c) (Syn.shift z) (Syn.shift f) (Syn.shift B)
  let F := scalarTest p (Syn.shift S) (Syn.shift q) (Syn.shift c) a.C a.Q
    (Syn.shift k) (Syn.shift f) (Syn.shift z) (Syn.shift B)
  let V := scaleMat (reciprocal (Syn.shift b)) (Syn.shift Z) (Syn.shift m) (Syn.shift s)
  Fm.all (prime p ⟶
    listInputs p (Syn.shift S) (Syn.shift q) (Syn.shift c) (Syn.shift Y) (Syn.shift X)
      a.C a.Q (Syn.shift k) (Syn.shift f) (Syn.shift J) (Syn.shift B) ⋏
    checks I.shift a.level a.aug p (identityMat (Syn.shift m)) V F T (Syn.shift m) (Syn.shift s)
      (succ (Syn.shift z)) (Syn.shift f))

theorem tests_of_raw (u : Span n) (hq : Γ ⊢[PRAAx] le two u.q) (hp : Γ ⊢[PRAAx] le two u.p)
    (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] a.rawTests I S q c Y X k f J z B b Z (u.N*m) s) :
    let e := u.generated Z m s
    Γ ⊢[PRAAx] a.tests e I S q c Y X k f J z B b e.originalColumns s := by
  intro e
  have rank := rank_dimensions e.table e.cols (sym (Γ := Γ) e.rows) (pivots e.rows)
  have read := u.recover_scaled Z (reciprocal b) s hq hp hm
  have all := control_at_primes b e.originalColumns Z (u.laws hq hp).andE₁ hm rank.andE₁ read
  dsimp only [tests]
  ipra_enter [hℓ]
  have lift := h.allOpen.wk.impE hℓ
  exact .andI lift.andE₁ (checks_of_control (all.allOpen.wk.impE hℓ) lift.andE₂)

#print axioms checks_of_control
#print axioms tests_of_raw

end LocalLift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
