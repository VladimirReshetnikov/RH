import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistGain
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCoefficientGain

/-! # Twisted determinant gain from two coefficient costs

The left and right stacks use independent minimizing changes.
Only the sum of the two determinant orders needs to fit the budget. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 39200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra


open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalGraphColumns (pairFits coefficientBasis pair_cost_floor)
open RationalIntegralColumns (auxiliary)
open RationalPrimeValuation (nonzero)
open TerminalCorrectedGram (Data)
open TerminalIndexNorm (gain)
open TerminalIndexSplit (identity identity_of_stacks subst_leftChange subst_rightChange)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Data n)

def costTests (p k c d P Q X Y : PTm n) (t s : ZT n) :=
  TerminalLocalCoefficient.coefficients p a.modulus a.degree ⋏
  auxiliary p P X a.rowCount k a.columnCount d ⋏ auxiliary p Q Y a.rowCount k a.columnCount d ⋏
  pairFits p P Q a.rowCount k d c t s

theorem gain_of_cost (p k c d P Q X Y : PTm n) (t s : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hk : Γ ⊢[PRAAx] le k a.columnCount) (hn : Γ ⊢[PRAAx] nonzero (a.q k))
    (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d)
    (cmp : Γ ⊢[PRAAx] comparisons a d P Q X Y)
    (cols : Γ ⊢[PRAAx] costTests a p k c d P Q X Y t s) :
    Γ ⊢[PRAAx] gain a p k c t := by
  let U := coefficientBasis P a.rowCount k d s p
  let V := coefficientBasis Q a.rowCount k d s p
  let A := RationalConstantMatrix.padded (transpose U k k) k d
  let B := RationalConstantMatrix.padded V k d
  have eq : Γ ⊢[PRAAx] identity a k (mixed P U X a.rowCount k a.columnCount d)
      (mixed Q V Y a.rowCount k a.columnCount d) A d B d := by
    have l := basis_factor a.modulus a.degree A k d X a.columnCount hm hk
    have r := basis_factor a.modulus a.degree B k d Y a.columnCount hm hk
    refine identity_of_stacks a k (pad P d a.rowCount a.columnCount)
      (pad Q d a.rowCount a.columnCount) _ _ A d B d (basis A k d X a.columnCount) d
      (basis B k d Y a.columnCount) d _ _ hm cmp.andE₁ cmp.andE₂ l r ?_ ?_
    · ipra_rw [hw] using [subst_leftChange]
      exact mixed_left P U X a.rowCount k a.columnCount d hk
    · ipra_rw [hw] using [subst_rightChange]
      exact mixed_right Q V Y a.rowCount k a.columnCount d hk
  unfold costTests at cols
  ipra_rcases cols as ⟨field,left,right,fit⟩
  have floor := pair_cost_floor (F := a.modulus) (X := a.H k) P Q X Y s hp hm hk hw
    (a.input_at k hm).andE₂.andE₂ hn field left right eq
  change Γ ⊢[PRAAx] zle (ZT.ofNat a.degree * (ZT.ofNat (two*k)*s -
    ZT.ofNat (RationalGraphColumns.pairCost P Q a.rowCount k d s p)))
    (RationalPrimeValuation.value p (a.q k)) at floor
  unfold gain
  unfold pairFits at fit
  ipra_zle zsl floor + 𝔞 a.degree * zsl fit

#print axioms gain_of_cost

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
