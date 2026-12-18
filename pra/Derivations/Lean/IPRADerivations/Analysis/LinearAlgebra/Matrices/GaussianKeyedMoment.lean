import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianGroupedOutput
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPairScans

/-! # Moment bounds from four scans of keyed matrix terms

The key and weight determine all output labels by finite lookup.
Real and imaginary coordinates use the same labels. The test
bounds the diagonal and mixed contributions separately. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (add multiply)
open RationalMatrixFamilies (byOutput groupData)
open RationalMatrixFamilies.PairData (Scan)
open RationalMatrixFamilies.KeyLabels (tag all_labels)

structure KeyedTerms (n : ℕ) where
  real : PTm 2
  imag : PTm 2
  key : PTm 2
  weight : PTm 2
  length : PTm n
  realArg : PTm n
  imagArg : PTm n
  keyArg : PTm n

structure KeyedScans (n : ℕ) where
  realDiagonal : Scan n
  imagDiagonal : Scan n
  realMixed : Scan n
  imagMixed : Scan n

namespace KeyedTerms

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : KeyedTerms n)

def family := grouped a.real a.imag
def arg (s : PTm n) := groupedData s a.length a.realArg a.imagArg
def labels := tag a.key a.weight
def labelArg := pairT a.length a.keyArg

def diagonal (M s : PTm n) :=
  diagonalTotal (byOutput a.labels a.real) (byOutput a.labels a.imag) M s (succ a.length)
    (groupData a.length s a.labelArg a.realArg) (groupData a.length s a.labelArg a.imagArg)

def mixed (M s : PTm n) :=
  mixedTotal (byOutput a.labels a.real) (byOutput a.labels a.imag) M s (succ a.length)
    (groupData a.length s a.labelArg a.realArg) (groupData a.length s a.labelArg a.imagArg)

theorem split (M s : PTm n) :
    Γ ⊢[PRAAx] rationalLE (secondMoment a.family s M (a.arg s)) (add (a.diagonal M s) (a.mixed M s)) :=
  output_moment a.real a.imag s a.realArg a.imagArg (all_labels a.key a.weight M a.length a.keyArg)

structure Allocation (n : ℕ) where
  re : PTm n
  im : PTm n
  rePairs : PTm n
  imPairs : PTm n

def allocated (v : KeyedScans n) (M s A D : PTm n) (p : Allocation n) :=
  let test := fun (q : Scan n) side X x L R =>
    q.full side a.labels X s a.length M (succ a.length) a.labelArg x L R
  test v.realDiagonal false a.real a.realArg A p.re ⋏
    test v.imagDiagonal false a.imag a.imagArg A p.im ⋏
    test v.realMixed true a.real a.realArg D p.rePairs ⋏
    test v.imagMixed true a.imag a.imagArg D p.imPairs

def checks (v : KeyedScans n) (M s A B D E : PTm n) :=
  a.allocated v M s A D ⟨B,B,E,E⟩

theorem allocated_costs {v : KeyedScans n} {M s A D : PTm n} {p : Allocation n}
    (h : Γ ⊢[PRAAx] a.allocated v M s A D p) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode A) (a.diagonal M s)) (natCode (p.re+p.im)) ⋏
      rationalLE (multiply (natCode D) (a.mixed M s)) (natCode (p.rePairs+p.imPairs)) := by
  have cover := all_labels (Γ := Γ) a.key a.weight M a.length a.keyArg
  dsimp only [allocated] at h
  ipra_rcases h as ⟨r,i,u,w⟩
  exact .andI (diagonal_price (RationalClearedSums.pair_of_budgets
    (Scan.diagonal r) (Scan.diagonal i))) (mixed_price (RationalClearedSums.pair_of_budgets
      (Scan.mixed cover u) (Scan.mixed cover w)))

theorem costs {v : KeyedScans n} {M s A B D E : PTm n} (h : Γ ⊢[PRAAx] a.checks v M s A B D E) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode A) (a.diagonal M s)) (natCode (two*B)) ⋏
      rationalLE (multiply (natCode D) (a.mixed M s)) (natCode (two*E)) :=
  .andI (diagonal_price (diagonal_scans h.andE₁ h.andE₂.andE₁))
    (mixed_price (mixed_scans (all_labels a.key a.weight M a.length a.keyArg)
      h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂))

#print axioms split
#print axioms allocated_costs
#print axioms costs

end KeyedTerms

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
