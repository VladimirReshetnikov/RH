import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceFamily
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalThetaSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGramSamples

/-! A common sampled generator determines the monic relation, the
selected and auxiliary polynomial tables, and both global multipliers.
The solver still takes its own root samples. The two projected source
estimates are required there, with the conjugate coordinates on the left. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceGram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRealArithmetic (sign)
open GaussianRationalMetric (bounded)
open RationalGaussianEmbedding (embed)
open RationalMonicScalarNorm (norm)
open TerminalTraceGenerator (element relation)
open TerminalTraceFamily (family)
open TerminalThetaRows (polynomials width)
open TerminalThetaSamples (samples gram_tests)

structure Data (n : ℕ) where
  generator : PTm n
  degree : PTm n
  filling : PTm n
  conjugate : PTm n
  original : PTm n
  classes : PTm n
  rows : PTm n
  coordinates : PTm n
  columns : PTm n
  group : PTm n
  support : PTm n
  gamma : PTm n
  volume : PTm n

namespace Data

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Data n)

def packets (P r : PTm n) :=
  family a.generator a.degree P a.classes a.coordinates a.columns a.group a.support r

def block (P r : PTm n) :=
  polynomials a.filling (a.packets P r) (pred a.degree) a.classes a.rows a.coordinates
    a.columns a.group a.support

def field (r : PTm n) : TerminalCorrectedGram.Data n where
  modulus := relation a.generator a.degree
  degree := a.degree
  left := a.block a.conjugate r
  right := a.block a.original r
  rowCount := a.rows*a.classes
  columnCount := a.columns
  entryDegree := width (pred a.degree)
  gamma := element a.generator a.degree a.gamma
  volume := element a.generator a.degree a.volume

def bounds (P r W L M U V : PTm n) :=
  samples a.filling (a.packets P r) (pred a.degree) a.classes a.rows a.coordinates
    a.columns a.group a.support ((a.field r).gramRoots W U V) a.degree r L M

theorem tests (r W L M U V : PTm n)
    (hb : Γ ⊢[PRAAx] le one a.rows) (hc : Γ ⊢[PRAAx] le one a.classes)
    (hr : Γ ⊢[PRAAx] le r a.columns)
    (left : Γ ⊢[PRAAx] a.bounds a.conjugate r W L M U V)
    (right : Γ ⊢[PRAAx] a.bounds a.original r W L M U V) :
    Γ ⊢[PRAAx] (a.field r).gramTests r W L M U V :=
  gram_tests a.filling (a.packets a.conjugate r) (a.packets a.original r) (pred a.degree)
    a.classes a.rows a.coordinates a.columns a.group a.support ((a.field r).gramRoots W U V)
    a.degree r L M hb hc hr left right

theorem estimate (r W L M U V : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (hb : Γ ⊢[PRAAx] le one a.rows) (hc : Γ ⊢[PRAAx] le one a.classes)
    (hr : Γ ⊢[PRAAx] le r a.columns) (hs : Γ ⊢[PRAAx] sign M) (hv : Γ ⊢[PRAAx] le one V)
    (sep : Γ ⊢[PRAAx] (a.field r).separable W)
    (pay : Γ ⊢[PRAAx] TerminalGramObservations.price a.columns r L M U V)
    (left : Γ ⊢[PRAAx] a.bounds a.conjugate r W L M U V)
    (right : Γ ⊢[PRAAx] a.bounds a.original r W L M U V) :
    Γ ⊢[PRAAx] bounded (embed (norm (a.field r).F (a.field r).D a.degree))
      (pw U a.degree) (pw V a.degree) :=
  (a.field r).aggregate r W L M U V hm (Common.one_le_mul _ _ hb hc) hr hs hv sep pay
    (a.tests r W L M U V hb hc hr left right)

#print axioms tests
#print axioms estimate

end Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceGram
