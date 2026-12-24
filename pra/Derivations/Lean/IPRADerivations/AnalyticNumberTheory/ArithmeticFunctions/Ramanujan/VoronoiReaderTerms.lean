import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiSelectorProducts
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProjectorComposition

/-! # Reading a single split place and a prefix of selected places

Both programs leave the place index free. The prefix program uses
the same selector data as the product of the selected matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open ModularArithmetic.Jacobi (placeSelector subst_placeSelector)
open LeanProofs.IPRA.Analysis.RationalBoundedInputs (reader subst_reader)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def placeData (q h T m E C y : PTm n) :=
  pairT (pairT (pairT q h) (pairT T m)) (pairT E (pairT C y))

def prefixData (q h M j v T m E C y : PTm n) :=
  pairT (selectorData q h M j v T m) (pairT E (pairT C y))

ipra_subst placeData [subst_pairT]
ipra_subst prefixData [subst_pairT,subst_selectorData]

def placeReader (f : PTm 2) : PTm 2 :=
  let z := fstT (fstT (var 1))
  let r := sndT (fstT (var 1))
  let w := sndT (var 1)
  reader f (fstT z) (fstT w) (sndT r) (fstT (sndT w))
    (placeSelector (fstT z) (sndT z) (fstT r) (sndT r) (var 0)) (sndT (sndT w))

def prefixReader (f : PTm 2) : PTm 2 :=
  let z := fstT (fstT (var 1))
  let r := sndT (fstT (var 1))
  let w := sndT (var 1)
  let t := sndT (sndT (sndT z))
  reader f (fstT z) (fstT w) (sndT r) (fstT (sndT w))
    (selectors (fstT z) (fstT (sndT z)) (fstT (sndT (sndT z))) (fstT t) (sndT t)
      (fstT r) (sndT r) (var 0)) (sndT (sndT w))

theorem placeReader_at (f : PTm 2) (q h T m E C y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (placeReader f) i (placeData q h T m E C y) ≐
      reader f q E m C (placeSelector q h T m i) y := by
  ipra_eval! [placeReader,placeData,subst_reader,subst_placeSelector]

theorem prefixReader_at (f : PTm 2) (q h M j v T m E C y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (prefixReader f) i (prefixData q h M j v T m E C y) ≐
      reader f q E m C (selectors q h M j v T m i) y := by
  ipra_eval! [prefixReader,prefixData,selectorData,factorData,subst_reader,subst_selectors]

#print axioms subst_placeData
#print axioms subst_prefixData
#print axioms placeReader_at
#print axioms prefixReader_at

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
