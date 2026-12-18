import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftRawImage
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeLevelComparison

/-! # Prime-wise image tests from a pair of lift operators

The local operators T and T' need only match the determinants of the
chain operators. In particular the starting spaces of individual lifts
can have different coordinates from the common space of the chain. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open GRH.TerminalGainFold (weighted)
open RationalArgmin (rationalEq)
open RationalLiftChainExchange (detBody)
open RationalLiftCompression (Lift)
open RationalProductValues (regular)
open RationalPulledMetric (rawGram)
open RationalScalarDeterminantGaussianEmbedding renaming product → scalarProduct

variable {Δ : List (Fm PTm 2)} {v m S : PTm 1} {R : ZB}
  {read test : Fm PTm 2} {T T' : PTm 2}

namespace LevelModel

theorem initial_regular (X : LevelModel) (h : Δ ⊢[PRAAx] X.conditions v m) :
    Δ ⊢[PRAAx] regular (detBody X.B X.d) (Syn.shift m) X.key :=
  h.andE₂.andE₂.andE₂.andE₂.andE₁

end LevelModel

namespace LiftComparison

variable (W : LiftComparison) (X Y : LevelModel)

def rawImages (T T' : PTm 2) (R : ZB) (m S : PTm 1) :=
  let n := Syn.shift m
  let p : PTm 2 := var 0
  let z := pairT p (var 1)
  let i : PTm 3 := var 0
  let L := W.L.atEntry i (Syn.shift (Syn.shift W.u))
  let P := W.P.atEntry i (Syn.shift W.r)
  let x := Syn.shift X.key
  let y := Syn.shift Y.key
  Fm.all (lt i (Syn.shift n) ⟶
    rawGram X.A X.S X.B X.d X.q (inst2 T i x) L.H L.V L.m L.k i x ⋏
    rawGram Y.A Y.S Y.B Y.d Y.q (inst2 T' i y) P.H P.V P.m L.k i y ⋏
    L.pairingTests P (Syn.shift p) (Syn.shift (Syn.shift S))
      (inst2 (detBody X.B X.d) i x) (inst2 (detBody Y.B Y.d) i y)
      ((weighted R one).val i (Syn.shift z)))

theorem images_of_raw (hx : Δ ⊢[PRAAx] X.conditions v m) (hy : Δ ⊢[PRAAx] Y.conditions v m)
    (h : Δ ⊢[PRAAx] W.rawImages X Y T T' R m S) :
    Δ ⊢[PRAAx] W.L.images W.P X.fiber.diagram.D Y.fiber.diagram.D X.fiber.diagram.initial
      Y.fiber.diagram.initial (weighted R one) (var 0) (Syn.shift m) (Syn.shift S) X.key Y.key
      (Syn.shift W.u) W.r (pairT (var 0) (var 1)) := by
  unfold Lift.images
  refine .allI (.impI ?_)
  have a := h.allOpen.wk.impE (Prf.hyp0 (Γ := Δ.map Fm.shift))
  exact Lift.image_of_raw ((X.initial_regular hx).allOpen.wk.impE Prf.hyp0)
    ((Y.initial_regular hy).allOpen.wk.impE Prf.hyp0) a.andE₁ a.andE₂.andE₁ a.andE₂.andE₂

theorem charged_of_images (hp : Δ ⊢[PRAAx] Primes.prime (var 0))
    (hx : Δ ⊢[PRAAx] X.conditions v m) (hy : Δ ⊢[PRAAx] Y.conditions v m)
    (h : Δ ⊢[PRAAx] W.rawImages X Y T T' R m S) :
    Δ ⊢[PRAAx] W.charged X.fiber Y.fiber R m S :=
  Lift.charges_of_image hp (W.images_of_raw X Y hx hy h)

theorem level_point_of_raw (hp : Δ ⊢[PRAAx] Primes.prime (var 0))
    (hm : Δ ⊢[PRAAx] le two (Syn.shift m))
    (hx : Δ ⊢[PRAAx] X.conditions v m) (hy : Δ ⊢[PRAAx] Y.conditions v m)
    (same : Δ ⊢[PRAAx] rationalEq (scalarProduct X.A (Syn.shift m) X.key)
      (scalarProduct Y.A (Syn.shift m) Y.key))
    (volume : Δ ⊢[PRAAx] read) (slots : Δ ⊢[PRAAx] test)
    (h : Δ ⊢[PRAAx] W.rawImages X Y T T' R m S) :
    Δ ⊢[PRAAx] W.levelPoint X Y R v m S read test :=
  .andI hm (.andI hx (.andI hy (.andI same
    (.andI volume (.andI slots (W.charged_of_images X Y hp hx hy h))))))

#print axioms LevelModel.initial_regular
#print axioms images_of_raw
#print axioms charged_of_images
#print axioms level_point_of_raw

end LiftComparison
end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
