import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianAmbientMoment
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianKeyedBudget

/-! # An orbit estimate from a keyed approximation of the compressions

Use the fourth power of the base as the Young weight. The four
scan prices share a single upper bound and the error is tested
on entries of the original compression family. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra

structure OrbitScans (n : ℕ) where
  terms : KeyedTerms n
  scans : KeyedScans n
  prices : KeyedTerms.Allocation n

namespace OrbitScans

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : OrbitScans n) {U : PTm 2}
  {G W N m s b u : PTm n}

def tests (U : PTm 2) (G W N m s b u : PTm n) :=
  let d := pw b (num 4)
  let x := orbitData G W m s u
  le a.prices.total ((d+num 3)*(s*s)) ⋏
    a.terms.allocated a.scans N s d d a.prices ⋏
    levelRadius (differences (compressions U) a.terms.family) s N
      (differenceData s x (a.terms.arg s)) one (d*succ N)

theorem ambient (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] a.tests U G W N m s b u) :
    Γ ⊢[PRAAx] ambientMoment U G W N m s b u :=
  a.terms.approximate_moment a.scans a.prices (pw_one_le hb _) h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂

#print axioms ambient

end OrbitScans

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
