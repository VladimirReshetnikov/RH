import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftKernel

/-! Separate the parameters of the coordinate interpolation from the
retained polynomial indices before expanding the product over sites. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalHorner (evaluate subst_evaluate)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open ImageReadout (inverse subst_inverse)
open MinorSite (polynomial subst_polynomial)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def left (p J c F w U : PTm n) := pairT (pairT (pairT p J) (pairT c F)) (pairT w U)
ipra_subst left

def right (D B v : PTm n) := pairT D (pairT B v)
ipra_subst right

def data (p J c F w U D B v : PTm n) := pairT (left p J c F w U) (right D B v)
ipra_subst data

def scalarBody : PTm 3 :=
  let a := fstT (fstT (var 2))
  let b := sndT (fstT (var 2))
  let d := sndT (var 2)
  let W := siteWeight (fstT a) (sndT a) (fstT b) (var 0)
  kernel W (digit (sndT b) (fstT d) (var 0)) (sndT d) (var 1)

def valueBody : PTm 3 :=
  let x := sndT (var 2)
  evaluate (MinorSite.polynomial (fstT (var 2)) (var 0) (digit (fstT x) (sndT x) (var 0))) (gridPoint (var 1))

def combinedBody : PTm 3 :=
  qmul (inst3 scalarBody (var 0) (var 1) (fstT (var 2)))
    (inst3 valueBody (var 0) (var 1) (sndT (var 2)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift
