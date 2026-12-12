import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorCoordinate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceGram

/-! The two branches of a projected class row at an actual Gram
solver sample. The solver index s and the embedding label i are
distinct parameters. Both sides use the same query, so the label
does not depend on which coordinate or packet is being read. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceGram.Data

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open TerminalCrossPolynomial (value)
open TerminalGeneratorCoordinate (projected direct selectedRows directRows rate directRate)
open TerminalGeneratorProjection (query approx transport)
open TerminalGeneratorReadback (charge)
open TerminalThetaPolynomial (coordinate)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Data n)

def rootAt (r W U V s : PTm n) := entry ((a.field r).gramRoots W U V) s

def aligned (r W U V s i H Q D R : PTm n) :=
  query a.generator a.degree H Q D i (a.rootAt r W U V s) R

def classValue (P r W U V s p j y : PTm n) :=
  let C := TerminalThetaRows.classes (a.packets P r) (pred a.degree) a.classes a.coordinates a.columns
    a.group a.support (a.rootAt r W U V s)
  cell (entry C p) y j

private theorem read_class (P r W U V s p j y T : PTm n)
    (hp : Γ ⊢[PRAAx] lt p a.classes) (hj : Γ ⊢[PRAAx] lt j a.columns)
    (hy : Γ ⊢[PRAAx] lt y a.coordinates) (e : Γ ⊢[PRAAx] cell (a.packets P r) p j ≐ T) :
    Γ ⊢[PRAAx] a.classValue P r W U V s p j y ≐
      value (coordinate T (pred a.degree) a.coordinates a.group a.support y)
        (TerminalThetaPolynomial.degree (pred a.degree)) (a.rootAt r W U V s) := by
  refine (TerminalThetaProjection.projected (a.packets P r) (pred a.degree) a.classes a.coordinates
    a.columns a.group a.support (a.rootAt r W U V s) p y j hp hy hj).eqTrans
      (TerminalCrossPolynomial.congr ?_)
  refine (TerminalThetaProjection.at_class _ _ _ _ _ _ _ _ _ hy hj).eqTrans ?_
  ipra_congr (coordinate (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [e,.eqRefl (pred a.degree),.eqRefl a.coordinates,.eqRefl a.group,.eqRefl a.support,.eqRefl y]

theorem selected_at_root (P r W U V s i H Q D R B p j y : PTm n)
    (q : Γ ⊢[PRAAx] a.aligned r W U V s i H Q D R)
    (hp : Γ ⊢[PRAAx] lt p a.classes) (hr : Γ ⊢[PRAAx] le r a.columns)
    (hj : Γ ⊢[PRAAx] lt j r) (hy : Γ ⊢[PRAAx] lt y a.coordinates)
    (rows : Γ ⊢[PRAAx] selectedRows a.generator (cell P p j) a.degree D B y a.group a.support) :
    Γ ⊢[PRAAx] approx (a.classValue P r W U V s p j y)
      (projected (cell P p j) a.degree i y a.group a.support)
      (rate (charge a.degree H Q B) B a.group a.support) (a.group*((a.support*(B*B))*B)) R := by
  have e := TerminalTraceFamily.selected a.generator a.degree P a.classes a.coordinates a.columns
    a.group a.support r p j hp hr hj
  exact transport (a.read_class _ _ _ _ _ _ _ _ _ _ hp (le_trans hj hr) hy e) (.eqRefl _)
    (TerminalGeneratorCoordinate.selected a.generator (cell P p j) a.degree H Q D i
      (a.rootAt r W U V s) R B a.coordinates a.group a.support y q hy rows)

theorem auxiliary_at_root (P r W U V s i H Q D R B p j y : PTm n)
    (q : Γ ⊢[PRAAx] a.aligned r W U V s i H Q D R)
    (hp : Γ ⊢[PRAAx] lt p a.classes) (hX : Γ ⊢[PRAAx] le one a.support)
    (hr : Γ ⊢[PRAAx] le r j) (hj : Γ ⊢[PRAAx] lt j a.columns) (hy : Γ ⊢[PRAAx] lt y a.coordinates)
    (rows : Γ ⊢[PRAAx] directRows a.generator (cell P p j) a.degree D B y a.group) :
    Γ ⊢[PRAAx] approx (a.classValue P r W U V s p j y)
      (direct (cell P p j) a.degree i y a.group)
      (directRate (charge a.degree H Q B) B a.group) (a.group*(B*B)) R := by
  have e := TerminalTraceFamily.extra a.generator a.degree P a.classes a.coordinates a.columns
    a.group a.support r p j hp hj hr
  exact transport (a.read_class _ _ _ _ _ _ _ _ _ _ hp hj hy e) (.eqRefl _)
    (TerminalGeneratorCoordinate.extra a.generator (cell P p j) a.degree H Q D i
      (a.rootAt r W U V s) R B a.coordinates a.group a.support y q hX hy rows)

#print axioms selected_at_root
#print axioms auxiliary_at_root

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceGram.Data
