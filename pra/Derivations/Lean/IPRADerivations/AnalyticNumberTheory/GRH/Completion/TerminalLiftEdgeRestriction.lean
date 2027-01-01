import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalPolynomialInitialRestriction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftEdgeProfile

/-! # Restricting square polynomials to a lift edge

Each diagram inclusion is constant across all sampling points. Apply
it to the polynomial coefficients and then, on the first edge only,
apply the source column. Budget the two errors in reverse order. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 72000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Signum (sg)
open GaussianIntegerCells (integerRect subst_integerRect)
open GaussianMatrixEnergy (firstStep)
open GaussianRationalRightMapRank (rightMap)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalArithmetic (select)
open RationalMonicMatrixTerms
open TerminalGainCofinalSource (data)
open TerminalLiftDiagramReader (width subst_width)
open TerminalRateDiagramRows (rowProgram)
open TerminalRowGramVariation (entriesClose subst_entriesClose)

def restrictEdge {n : ℕ} (j A y U m : PTm n) :=
  let r := width rowProgram (succ j) y
  let k := width rowProgram j y
  firstAction j (rightAction A (edgeInclusion j y) r r k m) U r k one m

ipra_subst restrictEdge [subst_firstAction,subst_rightAction,subst_width,subst_edgeInclusion,one]

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t j : PTm 1)

def squarePrecision (D : PTm 1) :=
  let k := levelWidth s x t j
  rightPrecision (edgeEmbedding s x t j) (edgeWidth s x t j) k
    (firstPrecision j (seedColumn s x t) k one D)

theorem squarePrecision_pos {D : PTm 1} (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (squarePrecision s x t j D) :=
  rightPrecision_pos _ _ _ (firstPrecision_pos _ _ _ _ hd)

private theorem seed_integer_at_zero :
    Γ ⊢[PRAAx] (j ≐ zero) ⟶ integerRect (seedColumn s x t) (levelWidth s x t j) one := by
  apply Prf.impI
  have start : (j ≐ zero) :: Γ ⊢[PRAAx] j ≐ zero := Prf.hyp (by simp)
  ipra_rw [← profile_width s x t j,start,profile_width s x t zero] using [subst_integerRect,subst_width]
  exact seedColumn_integer s x t

theorem restrict_error (A m z X D : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hj : Γ ⊢[PRAAx] lt j (data s x t one zero).lifts)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one D)
    (near : Γ ⊢[PRAAx] entriesClose (matrixAt A (edgeWidth s x t j) (edgeWidth s x t j) m z) X
      (edgeWidth s x t j) (edgeWidth s x t j) one (squarePrecision s x t j D)) :
    let r := edgeWidth s x t j
    let k := levelWidth s x t j
    let w := select (sg j) one k
    let U := seedColumn s x t
    Γ ⊢[PRAAx] entriesClose (matrixAt (restrictEdge j A (edgeProfile s x t) U m) r w m z)
      (firstStep j (rightMap X (edgeEmbedding s x t j) r r k) U r k one) r w one D := by
  intro r k w U
  dsimp only [restrictEdge]
  ipra_rw [edgeInclusion_at s x t j,profile_width s x t j,profile_next s x t j]
    using [subst_entriesClose,subst_matrixAt,subst_firstAction,subst_rightAction]
  have inc := edgeEmbedding_integer s x t j srcF srcG six large hj
  exact first_error j _ U r k one m z _ hm hd (seed_integer_at_zero s x t j)
    (right_error A _ r r k m z X _ hm (firstPrecision_pos j U k one hd) inc near)

#print axioms subst_restrictEdge
#print axioms squarePrecision_pos
#print axioms restrict_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
