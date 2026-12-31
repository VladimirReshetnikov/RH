import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalClassEntries
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointBorder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingLookup
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftRankBound

/-! # The last lift point from a translated row point

At the final stage the lift rank exceeds the row rank by one.
The product in the row space is formed before appending the
identity. Its two factors may use different support cutoffs. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 68000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (nearRank auxiliaryRank admissible_rank_bounds)
open RationalBlockMatrices (blockDiagMat)
open RationalDoubleCoset (codeRows borderProduct border_product_at border_product_isometric
  isometric_point_congr subst_point subst_isometricPoint subst_borderProduct)
open RationalMatrixAlgebra (identityMat matMul matEq subst_matEq)
open SpreadBesselScale (sourceRank)
open TerminalNullChoice.Stage (liftRank rowRank rankIncrement)

theorem last_rank {n : ℕ} {Γ : List (Fm PTm n)} {X : PTm n}
    (hx : Γ ⊢[PRAAx] le (num 40) X) :
    Γ ⊢[PRAAx] liftRank X (nearRank X) ≐ rowRank X (nearRank X)+one := by
  have hm := (SpreadBesselScale.ranks X (le_trans (by ipra_le!) hx)).andE₁
  have lo := (admissible_rank_bounds X (le_trans (by ipra_le!) hx)).andE₂.andE₂.andE₁
  have mr : Γ ⊢[PRAAx] le (nearRank X) (succ (auxiliaryRank X)) :=
    le_trans hm (le_trans (le_base_pw (Common.one_le_succ (num 4))) (le_trans lo (le_succ_self _)))
  unfold liftRank rowRank sourceRank rankIncrement
  ipra_lc -natEq (eq_add_of_le mr)

def lastBorder (L R : PTm 2) (X D B t u : PTm 1) :=
  let h := two*fullCount (num 18480) X
  borderProduct L R (rowRank X (nearRank X)*h) h D B t u

variable {Γ : List (Fm PTm 1)} {L R : PTm 2} {d X D B t u : PTm 1}

theorem last_border_at (L R : PTm 2) (p D B t u : PTm 1)
    (hx : Γ ⊢[PRAAx] le (num 40) X) :
    let i := lastBorder L R X D B t u
    let h := two*fullCount (num 18480) X
    let m := rowRank X (nearRank X)*h
    let k := liftRank X (nearRank X)*h
    let A := RationalDoubleCoset.point L p D m t
    let Z := RationalDoubleCoset.point R p B m u
    Γ ⊢[PRAAx] matEq (RationalDoubleCoset.point codeRows p (fstT i) k (sndT i))
      (blockDiagMat (matMul A Z m m m) (identityMat h) m h) k k := by
  intro i h m k A Z
  have dim : Γ ⊢[PRAAx] k ≐ m+h := by
    unfold k m
    ipra_rw [last_rank hx]
    ipra_ring
  ipra_rw [dim] using [subst_matEq,subst_point]
  exact border_product_at L R p m h D B t u

theorem last_border_point (hx : Γ ⊢[PRAAx] le (num 40) X)
    (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239)
    (f : Γ ⊢[PRAAx] movingPoint L d X (rowRank X (nearRank X)) D t)
    (g : Γ ⊢[PRAAx] movingPoint R d X (rowRank X (nearRank X)) B u) :
    let i := lastBorder L R X D B t u
    Γ ⊢[PRAAx] movingPoint codeRows d X (liftRank X (nearRank X)) (fstT i) (sndT i) := by
  have alg := (trace_basis_at_level d X res).andE₂.andE₁.andE₁
  have e := border_product_isometric one alg f g
  dsimp only at e
  ipra_rw [one_mul _] at e using [subst_isometricPoint,subst_borderProduct]
  exact isometric_point_congr (.eqRefl _) (last_rank hx) e

#print axioms last_rank
#print axioms last_border_at
#print axioms last_border_point

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
