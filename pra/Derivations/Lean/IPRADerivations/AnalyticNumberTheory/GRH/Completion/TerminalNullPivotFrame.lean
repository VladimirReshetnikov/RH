import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerColumns

/-! Use one monic quotient for both the filling evaluation and the change of directions. The two degree bounds depend only on the family and on the place and label ranges. -/

set_option autoImplicit false
set_option maxHeartbeats 1740000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Valuation (val)
open RationalPrimeValuation (nonzero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthPackedMinor (width)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure FrameData (n : ℕ) where
  family : Family n
  p : PTm n
  J : PTm n
  S : PTm n
  m : PTm n
  N : PTm n
  r : PTm n
  Q : PTm n
  marks : PTm n
  counts : PTm n
  forward : PTm n
  inverse : PTm n
  edges : PTm n

namespace FrameData

variable (a : FrameData n)

def degree :=
  a.family.fieldDegree a.p a.J + pw a.p a.J * pw a.family.radix (a.Q*directionStride a.m a.N)

def directions := kroneckerNetwork a.p a.J a.family.radix a.degree a.m a.N a.Q
def permutation := routes a.forward a.inverse a.Q a.r
def limited := boundedEdges a.edges a.J a.r

def cost := networkCosts a.p a.degree a.S a.m a.J a.directions a.marks a.counts
  a.forward a.inverse a.edges a.N a.r a.Q

def fees := directedFees a.p a.J a.marks a.counts a.forward a.inverse a.edges a.N a.r a.Q

def determinant (H : PTm n) := networkProduct a.p a.degree a.S H a.m a.J a.directions
  a.marks a.counts a.forward a.inverse a.edges a.N a.r a.Q

def sample (u R i : PTm n) := a.family.rowSample a.p a.degree a.S a.J u R i

def changed (u R i : PTm n) :=
  let H := rowOrder a.p u R i
  liftMul a.p a.degree a.S H (a.determinant H) (a.sample u R i)

theorem positive (hp : Γ ⊢[PRAAx] prime a.p) : Γ ⊢[PRAAx] le one a.degree :=
  le_trans (a.family.field_positive a.p a.J hp) (le_add_right _ _)

theorem direction_bound :
    Γ ⊢[PRAAx] le (pw a.p a.J * pw a.family.radix (a.Q*directionStride a.m a.N)) a.degree :=
  le_add_left _ _

theorem price (hp : Γ ⊢[PRAAx] prime a.p)
    (perm : Γ ⊢[PRAAx] a.permutation) (bounds : Γ ⊢[PRAAx] a.limited) :
    Γ ⊢[PRAAx] le a.cost a.fees :=
  network_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp (a.positive hp) perm bounds

theorem sample_live (u R i : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (h : Γ ⊢[PRAAx] a.family.valid)
    (hi : Γ ⊢[PRAAx] lt i a.family.size) (hq : Γ ⊢[PRAAx] nonzero (entry R i)) :
    let j := a.family.detection a.p a.J u R i
    Γ ⊢[PRAAx] lt j a.degree ⋏
      neg (rem (entry (a.sample u R i) j) (pw a.p (succ (rowOrder a.p u R i))) ≐ zero) :=
  a.family.target_detected _ _ _ _ _ _ _ hp h (le_add_right _ _) hi hq

end FrameData

#print axioms FrameData.positive
#print axioms FrameData.direction_bound
#print axioms FrameData.price
#print axioms FrameData.sample_live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
