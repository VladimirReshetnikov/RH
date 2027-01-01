import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianColumnError
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftMarkedPath

/-! # Reading the computed response in marked coordinates

First identify the computed column exactly, without assuming an
observation value. The requested response tolerance then determines
how closely the observed coordinates must match the computed ones. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 49000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalRowSpanGaussianEmbedding (matrix)
open TerminalCoefficientColumn (observations filledResponse)
open TerminalLiftCredit (adjusted levelWidth levelProjector queryReader projector_read)
open TerminalLiftKernel (Program)
open TerminalLiftPayload (rates)
open TerminalLiftPayload.Family (info read observationInput)
open TerminalLiftResidual (close subst_close productPrecision product_close)
open TerminalRateBudget (scale)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t B I K L v : PTm 1) (ε : PTm 2)

theorem marked_path_formula (W : PTm 1) (P : Program) (profile : Data 1)
    (A T U i j h τ a : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let d := markedTrace s x t profile
    let p := adjusted s x t B I K L
    let J := scale p.H v
    let F := projected s x t B I K L v ε W d.rows P
    let w := info d A T (var 0)
    let o := observationInput τ a x J (p.E*p.F) p.y i j h U w
    let Z := F.program.singleJet.withRates rates
    let e := read ε i j h U w
    let C := readSource s x t (Z.sum o p.k) one
    (Γ ⊢[PRAAx] Z.carriesAll (levelProjector (queryReader W)) o p.k) →
    (Γ ⊢[PRAAx] Z.restrict o p.k (read F.projection i j h U w) d.rows ≐
      rightMap (matrix d.filling d.rows d.coordinates)
        (branchCoordinates s x t I e C d.coordinates one) d.rows d.coordinates one) := by
  intro d p J F w o Z e C paths
  have width : Γ ⊢[PRAAx] Z.width o p.k ≐ levelWidth s x t (nearRank x) :=
    last_width s x t B I K L W τ a J (p.E*p.F) i j h U w srcF six large
  have last := projector_read (queryReader W) s x t B I K L (nearRank x) τ a J (p.E*p.F)
    i j h U w srcF six large (pw_one_le Common.one_le_two _)
  have input := path_coordinates s x t Z (queryReader W) o p.k width last paths
  unfold Program.restrict
  ipra_rw [width] using [subst_rightMap]
  exact (marked_read s x t I srcF srcG large ε d A T U i j h
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (Z.sum o p.k) C one input).eqSymm

def coordinatePrecision (d : Data 1) (q : PTm 1) :=
  productPrecision (matrix d.filling d.rows d.coordinates) d.rows d.coordinates q

theorem filled_close (d : Data 1) (V i C : PTm 1) {a q R : PTm 1}
    (ha : Γ ⊢[PRAAx] lt a d.support) (hq : Γ ⊢[PRAAx] le one q)
    (readout : Γ ⊢[PRAAx] R ≐ rightMap (matrix d.filling d.rows d.coordinates)
      C d.rows d.coordinates one)
    (err : Γ ⊢[PRAAx] close (observations V d.degree i d.coordinates d.support)
      C d.coordinates a zero one (coordinatePrecision d q)) :
    Γ ⊢[PRAAx] close (filledResponse (matrix d.filling d.rows d.coordinates) V d.degree i
      d.rows d.coordinates d.support) R d.rows a zero one q := by
  ipra_rw [readout] using [subst_close]
  exact product_close (matrix d.filling d.rows d.coordinates) d.rows ha (le_refl one) hq err

#print axioms marked_path_formula
#print axioms filled_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
