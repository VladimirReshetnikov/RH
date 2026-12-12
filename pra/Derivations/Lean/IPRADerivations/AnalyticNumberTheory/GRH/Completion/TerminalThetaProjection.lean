import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalThetaPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceProjectedCoordinates

/-! Read the same polynomial family in the class and column format
of the good-projection estimates. Row p and column j of P contain
the packet for that class and selected or auxiliary column. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaProjection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap)
open TerminalCrossPolynomial (value)
open TerminalSourceProjectedCoordinates (projectedColumn projectedCoordinates projected_coordinate_at)
open TerminalThetaPolynomial (coordinate degree inputs weights at_coordinate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def packet (A d N G X z : PTm n) :=
  pairT (inputs A d N G X z) (weights A d G z)

def sampleBody : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  packet (cell (fstT a) (var 0) (var 1)) (sndT a)
    (fstT (fstT b)) (sndT (fstT b)) (fstT (sndT b)) (sndT (sndT b))

def sample (P d c N k G X z : PTm n) :=
  table sampleBody c k (pairT (pairT P d) (pairT (pairT N G) (pairT X z)))

def classBody : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  coordinate (cell (fstT a) (sndT a) (var 1)) (fstT (fstT b))
    (sndT (fstT b)) (fstT (sndT b)) (sndT (sndT b)) (var 0)

def classTable (P d N k G X p : PTm n) :=
  table classBody N k (pairT (pairT P p) (pairT (pairT d N) (pairT G X)))

ipra_subst packet
ipra_subst sample
ipra_subst classTable

theorem at_sample (P d c N k G X z p j : PTm n) (hp : Γ ⊢[PRAAx] lt p c) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (sample P d c N k G X z) p j ≐ packet (cell P p j) d N G X z := by
  refine (table_lookup sampleBody c k (pairT (pairT P d) (pairT (pairT N G) (pairT X z))) p j hp hj).eqTrans ?_
  ipra_eval [sampleBody]

theorem at_class (P d N k G X p i j : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (classTable P d N k G X p) i j ≐ coordinate (cell P p j) d N G X i := by
  refine (table_lookup classBody N k (pairT (pairT P p) (pairT (pairT d N) (pairT G X))) i j hi hj).eqTrans ?_
  ipra_eval [classBody]

theorem at_column (P d c N k G X z p j : PTm n) (hp : Γ ⊢[PRAAx] lt p c) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] projectedColumn (sample P d c N k G X z) N G p j ≐
      rightMap (inputs (cell P p j) d N G X z) (weights (cell P p j) d G z) N G one := by
  have h := at_sample P d c N k G X z p j hp hj
  ipra_congr (rightMap (var 0) (var 1) (var 2) (var 3) one : PTm 4)
    with [h.fstE,h.sndE,.eqRefl N,.eqRefl G] using [projectedColumn,TerminalSourceProjectedCoordinates.inputs,
      TerminalSourceProjectedCoordinates.coefficients,TerminalSourceProjectedCoordinates.block,one]

theorem projected (P d c N k G X z p i j : PTm n)
    (hp : Γ ⊢[PRAAx] lt p c) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (entry (projectedCoordinates (sample P d c N k G X z) c N k G) p) i j ≐
      value (cell (classTable P d N k G X p) i j) (degree d) z := by
  refine (projected_coordinate_at _ _ _ _ _ _ _ _ hp hi hj).eqTrans ?_
  refine (GaussianScalarColumnSelection.cell_congr (at_column P d c N k G X z p j hp hj)
    (.eqRefl i) (.eqRefl zero)).eqTrans ?_
  exact ((TerminalCrossPolynomial.congr (at_class P d N k G X p i j hi hj)).eqTrans
    (at_coordinate _ _ _ _ _ _ _ hi)).eqSymm

#print axioms projected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaProjection
