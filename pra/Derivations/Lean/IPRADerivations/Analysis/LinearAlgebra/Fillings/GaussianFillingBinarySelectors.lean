import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBinaryFactors
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBlocks
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagProjection
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeed

/-! # Coding binary tests on equal-width blocks of a diagram

In each block of W slots use A*B consecutive slots starting at L.
The pair (a,b) replaces row a by the row chosen by bit (a,b) of
this block. All other slots keep their original leading selectors. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBinary

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence entry subst_entry)
open GaussianBinaryCorner (matrix subst_matrix testRow subst_testRow)
open GaussianFillingAction (byGroup byGroup_at)
open GaussianFillingBlocks (tag)
open GaussianInitialSelectors (initialRows subst_initialRows replacedRows subst_replacedRows)
open TerminalFillingProductAction (height subst_height)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f W k i j p : PTm n}

def test (w A B h p a b : PTm n) :=
  replacedRows h a (testRow w (A*B*p) B h a b)

def active (w A B h p t : PTm n) := test w A B h p (quo t B) (rem t B)

def slot (w A B h L p c r : PTm n) :=
  below c L (initialRows r)
    (below (monus c L) (A*B) (active w A B h p (monus c L)) (initialRows r))

private def slotBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  let i : PTm 2 := var 0
  let W := fstT (sndT y)
  slot (fstT (fstT x)) (sndT (fstT x)) (fstT (sndT x)) (sndT (sndT x)) (fstT y)
    (quo i W) (rem i W) (height (entry (sndT (sndT y)) i))

def selectors (w A B h L W D d : PTm n) :=
  sequence slotBody d (pairT (pairT (pairT w A) (pairT B h)) (pairT L (pairT W D)))

ipra_subst test [subst_replacedRows,subst_testRow]
ipra_subst active [subst_test,quo,rem,subst_ap2]
ipra_subst slot [subst_below,subst_initialRows,subst_active]
ipra_subst selectors [subst_sequence]

private def outerBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  selectors (var 0) (fstT (fstT x)) (sndT (fstT x)) (fstT (sndT x)) (sndT (sndT x))
    (fstT y) (fstT (sndT y)) (sndT (sndT y))

def family (A B h L W D d k : PTm n) :=
  sequence outerBody k (pairT (pairT (pairT A B) (pairT h L)) (pairT W (pairT D d)))

private def inputBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  matrix (fstT x) (sndT x*fstT y*var 0) (fstT y) (fstT (sndT y)) (sndT (sndT y))

def inputs (w A B h m f : PTm n) :=
  sequence inputBody f (pairT (pairT w A) (pairT B (pairT h m)))

ipra_subst family [subst_sequence]
ipra_subst inputs [subst_sequence]

theorem family_at (A B h L W D d : PTm n) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] entry (family A B h L W D d k) j ≐ selectors j A B h L W D d := by
  ipra_seq hj [outerBody,subst_selectors]

theorem selectors_at (w A B h L W D : PTm n) {d : PTm n} (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] entry (selectors w A B h L W D d) i ≐
      slot w A B h L (quo i W) (rem i W) (height (entry D i)) := by
  ipra_seq hi [slotBody,subst_slot,quo,rem,subst_ap2,subst_height,subst_entry]

theorem inputs_at (w A B h m : PTm n) (hp : Γ ⊢[PRAAx] lt p f) :
    Γ ⊢[PRAAx] entry (inputs w A B h m f) p ≐ matrix w (A*B*p) B h m := by
  ipra_seq hp [inputBody,subst_matrix]

theorem group_at (w A B h m : PTm n) (hi : Γ ⊢[PRAAx] lt i (f*W)) :
    Γ ⊢[PRAAx] entry (byGroup tag (inputs w A B h m f) (f*W) W) i ≐
      matrix w (A*B*quo i W) B h m := by
  have hp := LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.quotient_lt hi
  have a := byGroup_at tag (inputs w A B h m f) W hi
  rw [LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.quotient_at] at a hp
  exact a.eqTrans (inputs_at w A B h m hp)

#print axioms subst_test
#print axioms subst_active
#print axioms subst_slot
#print axioms subst_selectors
#print axioms subst_family
#print axioms subst_inputs
#print axioms family_at
#print axioms selectors_at
#print axioms inputs_at
#print axioms group_at

end LeanProofs.IPRA.Analysis.GaussianFillingBinary
