import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteOrbitRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDyadicCollision
import IPRADerivations.Foundations.ShortExponent

/-! # The marked stage at a short odd hit

Use the hit exponent to restrict the table. The length of the route
family remains the number of gaps in the original stage. The same
row lists work for every filling at that stage. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage

open_ipra
open LeanProofs.IPRA.Foundations.LeastExponent (leastExponent short_exponent_le)
open LeanProofs.IPRA.Foundations.PermutationIncidence (exchangeFamily)
open ReducedResidues (forwardTable oppositeCodes)
open EvenPowerSupport (supportTable oriented)
open SiteRead (orbitLists orbitLengths orbitCodes aligned orbit_routes)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : PrimeStage n)

def shortStage (L i W : PTm n) : PrimeStage n :=
  let r := leastExponent a.p L
  let H := oriented a.p a.D (orbitCodes a.p a.q a.D W r)
  { a with marks := supportTable a.p a.q (succ (two*i)) a.D H }

/-- The first two conclusions give the width and stage guards. The
remaining ones give the rate, exchange and alignment used in the
threshold and the normalized product. -/
def shortFacts (L i W : PTm n) : Fm PTm n :=
  let b := a.shortStage L i W
  let r := leastExponent a.p L
  let U := oppositeCodes a.p a.D b.marks
  let F := forwardTable a.p a.D (a.branch.gaps a.t) (a.branch.count a.t)
  le (succ (two*i)) r ⋏ b.valid ⋏ b.earlyCovered L zero ⋏
    exchangeFamily F b.marks U (phi a.D) (a.branch.count a.t) ⋏
    aligned b.marks U (orbitLists a.p a.q a.D W) (orbitLengths a.p a.q a.D W r) (phi a.D) r

theorem short_hit (k i W : PTm n)
    (ok : Γ ⊢[PRAAx] a.valid) (inert : a.branch = .inert)
    (hq : Γ ⊢[PRAAx] le one a.q) (hd : Γ ⊢[PRAAx] dvd a.q a.D)
    (small : Γ ⊢[PRAAx] neg (dvd (pw two k) (a.p+one)))
    (large : Γ ⊢[PRAAx] dvd (pw two k) a.D)
    (short : Γ ⊢[PRAAx] lt (pw a.p (two*i)) (pw two k))
    (hit : Γ ⊢[PRAAx] dvd a.q (pw a.p (succ (two*i))+one)) :
    Γ ⊢[PRAAx] a.shortFacts (pw two k) i W := by
  let L := pw two k
  let b := a.shortStage L i W
  have routes := orbit_routes W (leastExponent a.p L) (succ a.t) ok.andE₂.andE₂.andE₁
    (gcd_prime ok.andE₁ ok.andE₂.andE₁) hq hd (Common.one_le_succ _) hit small large
  have ready : Γ ⊢[PRAAx] b.valid := ok
  have early := b.covered_of_dyadic k L zero ready inert small large routes.andE₁
  unfold shortFacts
  refine .andI (short_exponent_le ok.andE₁.andE₁ short)
    (.andI ready (.andI early (.andI ?_ routes.andE₂.andE₂)))
  change Γ ⊢[PRAAx] exchangeFamily
    (forwardTable a.p a.D (a.branch.gaps a.t) (a.branch.count a.t))
    b.marks (oppositeCodes a.p a.D b.marks) (phi a.D) (a.branch.count a.t)
  rw [inert]
  exact routes.andE₂.andE₁

#print axioms short_hit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage
