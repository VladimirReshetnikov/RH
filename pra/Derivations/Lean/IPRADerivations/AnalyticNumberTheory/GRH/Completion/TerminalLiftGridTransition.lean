import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftEdgeCoordinates

/-! # The rectangular transition at each lift

The initial and successor transitions share the same gain estimate.
Only the numerical inputs to the quadrature remain in the local test.
The two widths are computed by a single program on adjacent levels. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 47000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq)
open GaussianEuclideanDistanceName (fraction)
open GaussianGridMatrix (weights)
open GaussianMatrixEnergy (squaredGain subst_squaredGain squaredGain_right_isometry)
open GaussianRationalRightMapRank (rightMap)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Products (fact)
open RationalLogarithmRate (under)
open TerminalGainCofinalSource (data)
open TerminalGramProducer (ratio)
open TerminalLiftKernel.Program (quoteNum quoteDen)
open TerminalLiftPayload (packed rates)
open TerminalRateDirection (periodAt)

variable {Γ : List (Fm PTm 1)}

def transition (s : Inputs) (x t j k : PTm 1) (G σ : PTm 2) (v b extra p xπ z : PTm 1) :=
  let m := edgeWidth s x t j
  rightMap (edgeMatrix s x t j k G σ v b extra p xπ z) (edgeEmbedding s x t j)
    m m (levelWidth s x t j)

def edgeTests (s : Inputs) (x t B I M L j k T U P Q : PTm 1) (G σ τ : PTm 2)
    (v b extra xπ z : PTm 1) :=
  let a := adjusted s x t B I M L
  let R := a.E*a.F
  let count := edgeCoordinates s x t j
  let q := edgeGrid s x t j k extra xπ
  le one b ⋏ Permutation.invAll σ τ count v ⋏ le (normSq (fstT v) * U) (T * (b*b)) ⋏
    under T U R (ZT.ofNat (available (periodAt s x t I M L) (pw x (num 6)) a.E a.F)) ⋏
    weights G (q.size count) z (fraction P Q) ⋏ under P Q R (ZT.ofNat (R*pw x (num 50)))

theorem quoted_transition (s : Inputs) (x t B I M L j J k T U P Q : PTm 1)
    (G σ τ : PTm 2) (v b extra p xπ z e : PTm 1)
    (hJ : Γ ⊢[PRAAx] le one J)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M)
    (fit : Γ ⊢[PRAAx] le (M*succ (fact (pw (data s x t B zero).base two))) L)
    (hj : Γ ⊢[PRAAx] lt j (adjusted s x t B I M L).k)
    (tests : Γ ⊢[PRAAx] edgeTests s x t B I M L j k T U P Q G σ τ v b extra xπ z) :
    let a := adjusted s x t B I M L
    let u := packed x J (a.E*a.F) a.y e
    Γ ⊢[PRAAx] squaredGain (transition s x t j k G σ v b extra p xπ z)
      (levelWidth s x t (succ j)) (levelWidth s x t j)
      (ratio (quoteNum rates j J u) (quoteDen rates j J u)) := by
  intro a u
  dsimp only [edgeTests] at tests
  ipra_rcases tests as ⟨hb,inv,scalar,base,values,weight⟩
  have sq := quoted_edge s x t B I M L j J k T U P Q G σ τ v b extra p xπ z e
    hJ hb srcF srcG six large hB hM fit hj inv scalar base values weight
  ipra_rw [levelWidth_succ] using [subst_squaredGain]
  exact squaredGain_right_isometry (edgeEmbedding_gram s x t j srcF srcG six large hj) sq

#print axioms quoted_transition

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
