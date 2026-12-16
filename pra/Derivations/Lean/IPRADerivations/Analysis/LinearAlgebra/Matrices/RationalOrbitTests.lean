import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitMinors

/-! # Full orbit bound using cosets and leading-minor tests

All terms refer to the same group enumeration. The program for the
relative index is the inverse translation in the given action. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalClearedSums (weights)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalIndependentColumns (isometries)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerAbsorption (remainder)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerScore (multiplier empty)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (total)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerExtension (peak)

/-- Programs and bounds for the two cases at the maximizing assignment. -/
structure OrbitTests (n : ℕ) where
  approx : PTm 2
  fixer : PTm 2
  rank : PTm 2
  scalar : PTm 2
  closed : PTm 2
  coset : PTm 2
  vectorChild : PTm 2
  dualChild : PTm 2
  pairing : PTm 2
  vector : PTm 2
  dual : PTm 2
  kernel : PTm 2
  bad : PTm 2
  lastIndex : PTm n
  cosetCount : PTm n
  level : PTm n
  fieldSize : PTm n
  minorCount : PTm n
  dimension : PTm n
  fixerArg : PTm n
  testArg : PTm n
  approxArg : PTm n

variable {n : ℕ} {Γ : List (Fm PTm n)}

def OrbitTests.check (T : OrbitTests n) (U inv : PTm 2) (G H A N m s v b y u : PTm n) :=
  let i := peak (weights (orbitTerm U)) T.fixer T.rank T.lastIndex N b T.level
    (weightData U G H A N m s y) T.fixerArg
  let P := multiplier T.rank b T.level T.fixerArg i v
  let z := pairT i T.fixerArg
  empty T.fixer N T.fixerArg ⋏
    ((le (num 4*P*total T.fixer T.scalar N z T.testArg) (N*s) ⋏
      approximation U T.approx T.fixer (remainder T.scalar) G H A N m s y T.approxArg z T.testArg
        P b (num 8) one) ⋎
    (approximation U T.approx T.fixer (remainder T.closed) G H A N m s y T.approxArg z T.testArg
        P b (pw b (num 4)) (pw b (num 4)+one) ⋏
      minorData inv T.fixer T.coset T.rank T.vectorChild T.dualChild T.pairing T.vector T.dual
        T.kernel T.bad T.closed T.lastIndex N T.cosetCount b T.level T.fieldSize T.minorCount
        T.dimension u T.fixerArg i T.testArg))

theorem OrbitTests.bound {T : OrbitTests n} {U p inv : PTm 2} {G H A N m s v b y u : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hn : Γ ⊢[PRAAx] le one N) (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (act : Γ ⊢[PRAAx] leftAction U p inv N m y u)
    (hb : Γ ⊢[PRAAx] le (num 3) b) (near : Γ ⊢[PRAAx] nearIdentity (gramOp G H A m s) s b)
    (h : Γ ⊢[PRAAx] T.check U inv G H A N m s v b y u) :
    Γ ⊢[PRAAx] singleBound U G H A N m s v b y := by
  refine single_of_approximation (B := T.approx) (f := T.fixer) (rank := T.rank)
    (scalar := T.scalar) (closed := T.closed) (I := T.lastIndex) (k := T.level)
    (z := T.fixerArg) (u := T.testArg) (r := T.approxArg) gs gp hs hp hn iso hb near h.andE₁ ?_
  unfold approximationCases
  refine h.andE₂.orE (.orI₁ .hyp0) (.orI₂ (.andI Prf.hyp0.andE₁ ?_))
  exact orbit_closed gs.wk gp.wk hs.wk hp.wk hn.wk iso.wk act.wk (.eqRefl _) Prf.hyp0.andE₂

#print axioms OrbitTests.bound

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
