import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageCharge

/-! # Price collisions after the early powers have been covered

The input tests the full column on each power below the prescribed
ratio. The bound counts the actual unmarked sites, and keeps a factor
of the prime in the denominator after adding up the powers. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.GradedExponential (clear_rate)
open LeanProofs.IPRA.Algebra.FiniteSeries (positiveGaps positive_gap_at subst_positiveGaps)
open LeanProofs.IPRA.Algebra.FiniteSeries.GeometricQuotientSum (skipped skipped_of_le sum_le_of_skipped)
open LeanProofs.IPRA.Foundations.SeparableMatrixBound (byColumns)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open ReducedResidues (forwardTable subst_forwardTable)
open Totient (phi)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def collisionRows (p q D places x N b M E r : PTm k) :=
  pairT (phi D) (collisionData p q D places x N b M (forwardTable p D E r) E)
ipra_subst collisionRows [phi,subst_collisionData,subst_forwardTable]

private theorem row_le (p q D places x N b M s r i : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) (hd : Γ ⊢[PRAAx] dvd q D)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (D*N) b)
    (cop : Γ ⊢[PRAAx] gcd p D ≐ one) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] le
      (inst2 (pB collisionMatrix) i (collisionRows p q D places x N b M (positiveGaps s r) r))
      (x*b*liveCount q D M*quo (fact N) (pw p (succ (s*i)))) := by
  have bound := collision_column_le p q D places x N b M (positiveGaps s r) r i
    hq hD hd hx hN hb div cop hi
  refine le_trans bound ?_
  ipra_rw [positive_gap_at _ _ _ hi] using [OppositePowerSum.subst_oppositeWeight,pw,subst_ap2]
  ipra_le 𝔞 (x*b*liveCount q D M)*sl (OppositePowerSum.opposite_le q N (pw p (succ (s*i))))

theorem collision_scaled (μ p q D places x N b M s r t L V : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) (hd : Γ ⊢[PRAAx] dvd q D)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (D*N) b)
    (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (hp : Γ ⊢[PRAAx] le one p) (rate : Γ ⊢[PRAAx] le (succ t) (pw p s))
    (early : Γ ⊢[PRAAx] skipped (pB collisionMatrix)
      (collisionRows p q D places x N b M (positiveGaps s r) r) L V p s r) :
    Γ ⊢[PRAAx] le (t*L*collisionSum μ p q D places x N b M (positiveGaps s r) r)
      (succ t*μ*(fact N*(V*(x*b)*liveCount q D M))) := by
  unfold collisionSum byColumns
  refine le_congr ?_ (by ipra_ring)
    (mul_le_mul_left μ (sum_le_of_skipped _ _ (fact N) (x*b*liveCount q D M) _ _ _ _ _ _ hp rate early ?_))
  · unfold collisionRows
    ipra_ring
  ipra_enter [hi] with [hq,hD,hd,hx,hN,hb,div,cop]
    using [subst_collisionRows,subst_positiveGaps,subst_liveCount,↓Gcd.subst_gcd,dvd,rem,fact,subst_ap2]
  exact row_le _ _ _ _ _ _ _ _ _ _ _ hq hD hd hx hN hb div cop hi

namespace PrimeStage

variable (a : PrimeStage k)

def earlyCovered (L V : PTm k) : Fm PTm k :=
  let s := a.branch.step
  let r := succ a.t
  skipped (pB collisionMatrix)
    (collisionRows a.p a.q a.D a.places a.x a.N a.b a.marks (positiveGaps s r) r)
    (a.p*L) V a.p s r

theorem covered_of_le {L V : PTm k} (ok : Γ ⊢[PRAAx] a.valid) (h : Γ ⊢[PRAAx] le L V) :
    Γ ⊢[PRAAx] a.earlyCovered L V :=
  skipped_of_le _ _ _ _ _ _ _ (le_trans Common.one_le_two ok.andE₁.andE₁)
    (le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_left _ h))

theorem scaled_charge (L V : PTm k) (ok : Γ ⊢[PRAAx] a.valid)
    (hq : Γ ⊢[PRAAx] le one a.q) (hd : Γ ⊢[PRAAx] dvd a.q a.D)
    (early : Γ ⊢[PRAAx] a.earlyCovered L V) :
    Γ ⊢[PRAAx] le (a.p*L*a.branch.denominator a.p*a.collisions)
      (succ (a.branch.rate a.p)*two*(fact a.N*(V*(a.x*a.b)*liveCount a.q a.D a.marks))) := by
  unfold valid at ok
  ipra_rcases ok as ⟨hp,nd,hD,hx,hN,hb,div,_⟩
  have ratio := (a.branch.ratio a.p hp).andE₂
  apply clear_rate ratio.andE₁ ratio.andE₂.andE₁
  exact collision_scaled a.branch.step a.p a.q a.D a.places a.x a.N a.b a.marks
    a.branch.step (succ a.t) (a.branch.rate a.p) (a.p*L) V hq hD hd hx hN hb div (gcd_prime hp nd)
    (le_trans Common.one_le_two hp.andE₁) (le_congr ratio.andE₂.andE₂.eqSymm (.eqRefl _) (le_refl _)) early

#print axioms covered_of_le
#print axioms scaled_charge

end PrimeStage

#print axioms collision_scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
