import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairPrograms
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalJointCuts
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairSubst

/-! # Computing both pair tables from lattice cuts

The two sides determine the joint discriminant and each contributes
its own squared gauge. Count the common and equalizer blocks before
forming the two codimension labels. The ambient block count and the
moment exponent can differ. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges (subst_peak subst_squared)
open RationalCommonIndex (subst_pairValue)
open RationalMatrixFamilies (PairPrograms)

variable {n : ℕ}

def Cut.read (a : Cut 2) (w u : PTm n) : Cut n :=
  let get := fun t => inst2 t w u
  ⟨get a.common, get a.extra, get a.last, get a.p, get a.q, get a.inverse,
    get a.rank, get a.term, get a.minor, get a.index, get a.weight⟩

def Side.read (a : Side 2) (w u : PTm n) : Side n :=
  let get := fun t => inst2 t w u
  ⟨a.cut.read w u, get a.tests, get a.entries, get a.columns, get a.coefficients,
    get a.map, get a.target, get a.tail, get a.generators, get a.lift⟩

structure PairRow (n : ℕ) where
  x : Side n
  y : Side n
  J : PTm n
  j : PTm n
  t : PTm n
  M : PTm n
  N : PTm n
  T : PTm n
  f : PTm n
  l : PTm n
  k : PTm n

namespace PairRow

def read (a : PairRow 2) (w u : PTm n) : PairRow n :=
  let get := fun t => inst2 t w u
  ⟨a.x.read w u, a.y.read w u, get a.J, get a.j, get a.t, get a.M, get a.N,
    get a.T, get a.f, get a.l, get a.k⟩

def disc (a : PairRow n) := a.x.value a.y a.J a.j a.t a.M
def index (a : PairRow n) := quo a.x.cut.width (two*a.f)
def rank (a : PairRow n) := monus a.l a.index
def tag (a : PairRow n) := monus (monus a.l one) (quo a.x.cut.p (two*a.f))
def first (a : PairRow n) := a.x.cut.gauge a.M a.N a.f
def second (a : PairRow n) := a.y.cut.gauge a.M a.N a.f

def programs (a : PairRow 2) (cfg : PTm 1) (out piece left right : PTm 2) : PairPrograms :=
  ⟨pw a.disc (quo a.k two), pw a.T a.k, a.rank, a.tag, cfg, out, piece, left, right,
    pw a.first (quo a.k two), pw a.second (quo a.k two)⟩

theorem evaluate (a : PairRow 2) (cfg : PTm 1) (out piece left right : PTm 2) (w u : PTm n) :
    let p := a.programs cfg out piece left right
    let r := a.read w u
    inst2 p.d w u = pw r.disc (quo r.k two) ∧
    inst2 p.T w u = pw r.T r.k ∧
    inst2 p.rank w u = r.rank ∧
    inst2 p.tag w u = r.tag ∧
    inst2 p.firstGauge w u = pw r.first (quo r.k two) ∧
    inst2 p.secondGauge w u = pw r.second (quo r.k two) := by
  simp [programs, read, Side.read, Cut.read, disc, Side.value, rank, index, tag,
    first, second, Cut.gauge, Cut.maximum, Cut.width, inst2, subst_pairValue,
    subst_peak, subst_squared, one, two]

#print axioms evaluate

end PairRow
end LeanProofs.IPRA.Analysis.PairedDiscriminants
