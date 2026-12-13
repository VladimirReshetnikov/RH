import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLabelDirection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLabelFibre
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLabelFull

/-! The network and the source polynomial use the very same exponent at a common site.
A canonical diagram permits direct comparison at the unchanged input row. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthResidueUnitSearch (coordinateVector)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open TerminalBorderingColumns (input_column_count)
open GaussianRationalReciprocal (power)
open TerminalFillingPolynomialMinor (exponentAt)
open MinorAxis (setup)
open MinorSource (records)
open MinorSite (count radix siteValues)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem record_direction (a : FamilyNetwork n) (E V G C b s j r k : PTm n)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C a.m a.Q b) a.records a.Q)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hj : Γ ⊢[PRAAx] lt j (count a.records s))
    (ok : Γ ⊢[PRAAx] (a.family s).valid) (limited : Γ ⊢[PRAAx] le (a.family s).rank a.m)
    (hr : Γ ⊢[PRAAx] lt r a.m) (hc : Γ ⊢[PRAAx] lt k a.m) (hk : Γ ⊢[PRAAx] lt k a.N) :
    Γ ⊢[PRAAx] cell (entry a.directions s) k (globalRow E s r) ≐ coordinateVector a.degree
      (siteWeight a.p a.J a.spacing s * exponentAt (entry (entry E s) s)
        (radix a.records s) r k) :=
  labeled_direction a _ s r _ k hs
    (global_row_bound _ _ _ _ _ _ _ _ _ _ _ shape hs hj ok hr limited) hk
    (global_row_label _ _ _ _ _ _ _ _ _ _ _ shape hs hj ok hr k hc)

theorem canonical_label (a : FamilyNetwork n) (E V G C b s j r k : PTm n)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C a.m a.Q b) a.records a.Q)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hj : Γ ⊢[PRAAx] lt j (count a.records s))
    (canonical : let f := a.family s
      Γ ⊢[PRAAx] f.diagram ≐ cellDiagram f.shape f.rank f.level)
    (limited : Γ ⊢[PRAAx] le (a.family s).rank a.m)
    (hr : Γ ⊢[PRAAx] lt r a.m) (hc : Γ ⊢[PRAAx] lt k a.m) :
    Γ ⊢[PRAAx] cell (entry (entry E s) s) r k ≐ pairT r k :=
  full_label _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ shape hs hj canonical
    (lt_congr (.eqRefl j) (input_column_count _ _ _ _ _) hj) limited hr hc

theorem canonical_direction (a : FamilyNetwork n) (E V G C b s j r k : PTm n)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C a.m a.Q b) a.records a.Q)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hj : Γ ⊢[PRAAx] lt j (count a.records s))
    (canonical : let f := a.family s
      Γ ⊢[PRAAx] f.diagram ≐ cellDiagram f.shape f.rank f.level)
    (limited : Γ ⊢[PRAAx] le (a.family s).rank a.m)
    (hr : Γ ⊢[PRAAx] lt r a.m) (hc : Γ ⊢[PRAAx] lt k a.m) (hk : Γ ⊢[PRAAx] lt k a.N) :
    Γ ⊢[PRAAx] cell (entry a.directions s) k r ≐ coordinateVector a.degree
      (siteWeight a.p a.J a.spacing s * exponentAt (entry (entry E s) s)
        (radix a.records s) r k) :=
  labeled_direction a _ s r r k hs hr hk
    (canonical_label a E V G C b s j r k shape hs hj canonical limited hr hc)

theorem canonical_scalar (a : FamilyNetwork n) (E V G C b s j r k z : PTm n)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C a.m a.Q b) a.records a.Q)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hj : Γ ⊢[PRAAx] lt j (count a.records s))
    (canonical : let f := a.family s
      Γ ⊢[PRAAx] f.diagram ≐ cellDiagram f.shape f.rank f.level)
    (limited : Γ ⊢[PRAAx] le (a.family s).rank a.m)
    (hr : Γ ⊢[PRAAx] lt r a.m) (hc : Γ ⊢[PRAAx] lt k a.m) :
    Γ ⊢[PRAAx] cell (entry (siteValues (entry E s) (radix a.records s) a.m a.Q z) s) r k ≐
      power z (pw (radix a.records s) (pairT r k)) := by
  refine (scalar_at (entry E s) (radix a.records s) a.m a.Q z s r k hs hr hc).eqTrans ?_
  unfold exponentAt
  have cellEq := canonical_label a E V G C b s j r k shape hs hj canonical limited hr hc
  ipra_congr (power (var 0) (pw (var 1) (var 2)) : PTm 3)
    with [.eqRefl z, .eqRefl (radix a.records s), cellEq] using [GaussianRationalReciprocal.subst_power]

#print axioms record_direction
#print axioms canonical_label
#print axioms canonical_direction
#print axioms canonical_scalar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel
