import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairCoverage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairDomination

/-! # From local witnesses to an allocation over all selected outputs -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 9100

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Rates
  (data subst_data subst_multiplier)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p : PairData} {mixed : Bool} {tag X g : PTm 2}
variable {H s N M K J P t x z y v i m : PTm n}

def pieces (p : PairData) (mixed : Bool) (tag X : PTm 2) (H s N K J P t x z y i m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    (let test := p.covered mixed tag X (Syn.shift H) (Syn.shift s) (Syn.shift N)
      (Syn.shift P) (Syn.shift t) (Syn.shift m) (Syn.shift J) (Syn.shift x)
      (pairT (Syn.shift i) (Syn.shift z)) (pairT (Syn.shift i) (Syn.shift y))
      (Syn.shift i) (var 0)
    if mixed then test else neg (var 0 ≐ zero) ⟶ test))

def selection (p : PairData) (mixed : Bool) (tag X g : PTm 2) (H s N M K J P t x z y v : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ p.pieces mixed tag X (Syn.shift H) (Syn.shift s) (Syn.shift N)
    (Syn.shift K) (Syn.shift J) (Syn.shift P) (Syn.shift t) (Syn.shift x)
    (Syn.shift z) (Syn.shift y) (var 0) (inst2 g (var 0) (Syn.shift v)))

theorem assigned_of_pieces (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (Q : PTm n) (h : Γ ⊢[PRAAx] p.pieces mixed tag X H s N K J P t x z y i m) :
    Γ ⊢[PRAAx] assigned mixed tag X p.left p.right p.out p.piece p.rates.weights H s N K J
      x x x x z y (data J P Q t x) (m * (p.rates.multiplier J P x * Q)) i := by
  unfold assigned
  cases mixed
  · ipra_enter [hj,ne] with [hs,hp] using [subst_symmetric,subst_positivePivots,subst_data,
      subst_multiplier,subst_activePairs,subst_address]
    exact pairs_of_covered hs hp _ ((h.allOpen.wk.wk.impE hj).impE ne)
  · ipra_enter [hj] with [hs,hp] using [subst_symmetric,subst_positivePivots,subst_data,
      subst_multiplier,subst_activePairs,subst_address]
    exact pairs_of_covered hs hp _ (h.allOpen.wk.impE hj)

theorem allocations_of_selection (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (Q D L : PTm n) (h : Γ ⊢[PRAAx] p.selection mixed tag X g H s N M K J P t x z y v) :
    Γ ⊢[PRAAx] allocations (p.rates.family p.label p.out J D P L Q t x)
      mixed tag X p.left p.right p.piece g H s N M K x x x z y v Q := by
  unfold allocations
  dsimp only [LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Rates.family]
  ipra_enter [hi] with [hs,hp] using [subst_symmetric,subst_positivePivots,subst_data,subst_multiplier,
    subst_assigned,subst_inst2]
  exact assigned_of_pieces hs hp _ (h.allOpen.wk.impE hi)

#print axioms allocations_of_selection

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData
