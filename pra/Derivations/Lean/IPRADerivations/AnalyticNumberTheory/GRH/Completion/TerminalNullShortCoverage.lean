import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.OppositePowerSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDyadicCollision

/-! # Reduce the early coverage test to short partner congruences

The table is unrestricted when there is no qualifying index.
At a hit it suffices that each pair has a marked endpoint or lies
outside the class of one. This condition depends only on the marks
and the routes, independently of the price of the two sites. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (positiveGaps positive_gap_at subst_positiveGaps)
open LeanProofs.IPRA.Algebra.FiniteSeries.GeometricQuotientSum (skipped)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open ReducedResidues (forwardTable subst_forwardTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem row_disabled (p q D places x N b M s r i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) (hd : Γ ⊢[PRAAx] dvd q D)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (D*N) b)
    (cop : Γ ⊢[PRAAx] gcd p D ≐ one) (hi : Γ ⊢[PRAAx] lt i r)
    (hit : Γ ⊢[PRAAx] lt (pw p (succ (s*i))) N ⟶ dvd q (pw p (succ (s*i))+one) ⟶
      separatedColumn q D M (forwardTable p D (positiveGaps s r) r) i) :
    Γ ⊢[PRAAx] inst2 (pB collisionMatrix) i
      (collisionRows p q D places x N b M (positiveGaps s r) r) ≐ zero := by
  have bound := collision_column_le p q D places x N b M (positiveGaps s r) r i
    hq hD hd hx hN hb div cop hi
  ipra_rw [positive_gap_at _ _ _ hi] at bound using
    [OppositePowerSum.subst_oppositeWeight,pw,subst_ap2]
  refine OppositePowerSum.zero_on_support bound (.impI (.impI ?_))
  exact collision_column_zero _ _ _ _ _ _ _ _ _ _ _ ((hit.wk.wk.impE .hyp1).impE .hyp0)

namespace PrimeStage

variable (a : PrimeStage n)

def shortPairs (L V : PTm n) : Fm PTm n :=
  let s := a.branch.step
  let r := succ a.t
  let y := pw (Syn.shift a.p) (succ (Syn.shift s*var 0))
  let R := forwardTable a.p a.D (positiveGaps s r) r
  .all (lt (var 0) (Syn.shift r) ⟶ lt (Syn.shift V*y) (Syn.shift (a.p*L)) ⟶
    lt y (Syn.shift a.N) ⟶ dvd (Syn.shift a.q) (y+one) ⟶
    separatedColumn (Syn.shift a.q) (Syn.shift a.D) (Syn.shift a.marks) (Syn.shift R) (var 0))

theorem covered_of_short_pairs (L V : PTm n) (ok : Γ ⊢[PRAAx] a.valid)
    (hq : Γ ⊢[PRAAx] le one a.q) (hd : Γ ⊢[PRAAx] dvd a.q a.D)
    (hits : Γ ⊢[PRAAx] a.shortPairs L V) :
    Γ ⊢[PRAAx] a.earlyCovered L V := by
  unfold valid at ok
  ipra_rcases ok as ⟨hp,nd,hD,hx,hN,hb,div,_⟩
  have cop := gcd_prime hp nd
  dsimp only [earlyCovered,skipped]
  dsimp only [shortPairs] at hits
  ipra_enter [hi,early] with [hq,hD,hd,hx,hN,hb,div,cop]
    using [subst_collisionRows,subst_positiveGaps,↓Gcd.subst_gcd,dvd,rem,subst_ap2]
  have live := hits.allOpen.wk.wk.impE hi
  simp only [Syn.shift,subst_forwardTable,subst_positiveGaps,
    ConciseIPRA.PTm.subst_succ,PTm.subst_mul] at live
  exact row_disabled _ _ _ _ _ _ _ _ _ _ _ hq hD hd hx hN hb div cop hi (live.impE early)

#print axioms covered_of_short_pairs

end PrimeStage
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
