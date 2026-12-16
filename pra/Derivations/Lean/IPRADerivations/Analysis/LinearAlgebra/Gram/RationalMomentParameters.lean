import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOpenMeasure
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMinorSamples

/-! # Shared arithmetic for a table of matrix moment estimates

Keep the tests independent of the row and the two projected terms.
In particular the comparison between multiplicity times coordinates
and the identity amount is made only once. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkConditions (tests)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkFilling (bessel)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra (matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure MomentParameters (n : ℕ) where
  b : PTm n
  q : PTm n
  p : PTm n
  N : PTm n
  k : PTm n
  f : PTm n
  ρ : PTm n
  w : PTm n
  u : PTm n
  gap : PTm n
  a : PTm n
  g : PTm n
  B : PTm n
  C : PTm n
  m : PTm n
  R : PTm n
  L : PTm n
  P : PTm n
  z : PTm n
  v : PTm n
  J : PTm n

namespace MomentParameters

variable {s : MomentParameters n} {H Z A E : PTm n}

def level (s : MomentParameters n) := s.q*s.p
def identityAmount (s : MomentParameters n) := bessel s.q s.p s.k s.f s.ρ s.B*s.m
def cost (s : MomentParameters n) := pw s.N (s.k*s.f)
def divisor (s : MomentParameters n) := Frame.divisor s.a s.g s.b s.w s.gap s.u s.k s.f s.ρ
def amount (s : MomentParameters n) := Frame.amount s.B s.m s.C s.N s.a s.g s.b s.k s.f s.ρ

def atLevel (s : MomentParameters n) (r : PairRow n) :=
  {r with M := s.level, N := s.N, k := s.k, f := s.f}

def clocks (s : MomentParameters n) :=
  tests s.b s.q s.p s.N s.k s.f s.ρ s.w s.u s.gap s.a s.g ⋏
  Gauges.parameters s.b s.level s.N (succ s.ρ) s.f ⋏
  le (num 32000*pw (succ s.ρ) (num 9)) s.k ⋏ s.k ≐ two*quo s.k two ⋏
  le one s.v ⋏ le one s.z ⋏ le s.z (num 4*s.v) ⋏ le one s.a ⋏
  le s.a (s.J*s.g) ⋏ le (pw (num 8*s.k*s.J) (num 4)) s.b

def bounds (s : MomentParameters n) :=
  Frame.budgets s.R s.m s.L s.b s.q s.p s.N s.k s.f s.ρ s.w s.u s.gap s.a s.g s.B s.C ⋏
  le one s.C ⋏ le one s.P ⋏ le one s.L ⋏ le (s.P*s.C) s.identityAmount ⋏
  le s.C (pw s.b (two*(s.k*s.f))) ⋏
  le (s.L*s.identityAmount) (s.R*(s.m*s.m)) ⋏
  le (pw (pw s.b (num 5)) (s.k*s.f)*s.amount)
    (pw s.level (s.k*s.f)*(s.divisor*s.identityAmount))

def ready (s : MomentParameters n) (H : PTm n) :=
  symmetric H s.m ⋏ positivePivots H s.m ⋏ s.clocks ⋏ s.bounds

def shift (s : MomentParameters n) : MomentParameters (n+1) :=
  ⟨Syn.shift s.b, Syn.shift s.q, Syn.shift s.p, Syn.shift s.N, Syn.shift s.k,
    Syn.shift s.f, Syn.shift s.ρ, Syn.shift s.w, Syn.shift s.u, Syn.shift s.gap,
    Syn.shift s.a, Syn.shift s.g, Syn.shift s.B, Syn.shift s.C, Syn.shift s.m,
    Syn.shift s.R, Syn.shift s.L, Syn.shift s.P, Syn.shift s.z, Syn.shift s.v,
    Syn.shift s.J⟩

theorem shift_ready (h : Γ ⊢[PRAAx] s.ready H) :
    Γ.map Fm.shift ⊢[PRAAx] s.shift.ready (Syn.shift H) := by
  simpa [ready,shift,clocks,bounds,amount,divisor,level,identityAmount,Fm.shift,Syn.shift,
    RationalSymmetricFactorization.subst_symmetric,RationalSymmetricFactorization.subst_positivePivots,
    LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkConditions.subst_tests,
    LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkFilling.subst_bessel,
    Gauges.subst_parameters,Frame.subst_budgets,Frame.subst_amount,Frame.subst_divisor] using h.shift

#print axioms shift_ready

end MomentParameters

end LeanProofs.IPRA.Analysis.PairedDiscriminants
