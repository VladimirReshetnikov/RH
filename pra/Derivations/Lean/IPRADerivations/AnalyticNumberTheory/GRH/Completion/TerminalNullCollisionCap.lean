import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSurchargeSum
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.OppositePowerSum

/-! # Separate the collision sum into a reciprocal sum and a site count

A surviving long partner can only reduce the excess. Bounding that
excess by the source weight keeps the exact reciprocal quotient,
the strict cutoff, and the partner congruence in each column. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Algebra.FiniteSeries (positiveGaps)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SeparableMatrixBound (byColumns)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_left)
open OppositePowerSum (excess_cap oppositeWeight subst_oppositeWeight oppositeSum opposite_at subst_parameters)
open PrimeRemainderPlaceWeights (weight_cap)
open ReducedResidues (label subst_label forwardTable subst_forwardTable)
open TerminalNullChoice (liveMask subst_liveMask collision_read)
open Totient (phi)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def liveBody : PTm 2 :=
  let z := sndT (var 1)
  liveMask (fstT (var 1)) (label (fstT z) (var 0)) (entry (sndT z) (var 0))

def liveCount (q D M : PTm k) :=
  ap2 (sumF liveBody) (phi D) (pairT q (pairT D M))
ipra_subst liveCount [phi]

theorem live_at (q D M s : PTm k) :
    Γ ⊢[PRAAx] inst2 liveBody s (pairT q (pairT D M)) ≐
      liveMask q (label D s) (entry M s) := by
  ipra_eval [liveBody,subst_liveMask,subst_label,subst_entry]

theorem collision_fee_cap (p q D places x N b τ υ M M' e : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) (hd : Γ ⊢[PRAAx] dvd q D)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (D*N) b)
    (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (route : Γ ⊢[PRAAx] υ ≐ TerminalOriginalPrimeGain.partner D p e τ) :
    Γ ⊢[PRAAx] le (collisionFee p q places x N b τ υ M M' e)
      (x*b*oppositeWeight q N (pw p e)*liveMask q τ M) := by
  have cap := weight_cap (TerminalOriginalPrimeGain.selected places υ) D x N b (x*b) hD hx hN hb div (le_refl _)
  have drop := Common.mul_le_mul (Common.eqb_le_one M' zero) (excess_cap (u := pw p e) cap)
  have masks := collision_read q D (pw p e) τ υ M M' hq hD hd (coprime_pow_left cop e) route
  unfold collisionFee collisionExcess
  ipra_rw [masks]
  ipra_le [oppositeWeight] 𝔞 (quo (fact N) (pw p e)*liveMask q τ M*eqb (rem (pw p e+one) q) zero)*sl drop

private theorem collision_column_le (p q D places x N b M E r a : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) (hd : Γ ⊢[PRAAx] dvd q D)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (D*N) b)
    (cop : Γ ⊢[PRAAx] gcd p D ≐ one) (ha : Γ ⊢[PRAAx] lt a r) :
    let z := collisionData p q D places x N b M (forwardTable p D E r) E
    Γ ⊢[PRAAx] le (inst2 (pB collisionMatrix) a (pairT (phi D) z))
      (x*b*oppositeWeight q N (pw p (entry E a))*liveCount q D M) := by
  intro z
  ipra_rw [pB_at]
  unfold liveCount
  ipra_sum_lin on (phi D) [hs] with [hq,hD,hd,hx,hN,hb,div,cop,ha]
    using [z,subst_collisionData,subst_forwardTable,↓Gcd.subst_gcd,subst_entry,subst_oppositeWeight,
      phi,pw,dvd,rem,subst_ap2]
  ipra_rw [collision_matrix_at,live_at]
  exact collision_fee_cap _ _ _ _ _ _ _ _ _ _ _ _ hq hD hd hx hN hb div cop
    (forward_partner (Syn.shift p) _ _ _ _ _ hD cop ha hs).andE₂

theorem collision_cap (μ p q D places x N b M E r : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) (hd : Γ ⊢[PRAAx] dvd q D)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (D*N) b)
    (cop : Γ ⊢[PRAAx] gcd p D ≐ one) :
    Γ ⊢[PRAAx] le (collisionSum μ p q D places x N b M E r)
      (μ*(x*b*oppositeSum p q N E r*liveCount q D M)) := by
  unfold collisionSum
  apply mul_le_mul_left
  let z := collisionData p q D places x N b M (forwardTable p D E r) E
  suffices ∀ c, (Γ ⊢[PRAAx] le c r) → (Γ ⊢[PRAAx] le (byColumns collisionMatrix (phi D) c z)
      (x*b*oppositeSum p q N E c*liveCount q D M)) from this r (le_refl r)
  intro c hc
  unfold byColumns oppositeSum
  ipra_sum_lin on c [ha] with [hq,hD,hd,hx,hN,hb,div,cop,hc]
    using [z,subst_collisionData,subst_forwardTable,↓Gcd.subst_gcd,subst_parameters,subst_liveCount,
      phi,dvd,rem,subst_ap2]
  ipra_rw [opposite_at]
  exact collision_column_le _ _ _ _ _ _ _ _ _ _ _ hq hD hd hx hN hb div cop (le_trans ha hc)

theorem collision_of_no_hit (μ p q D places x N b M E r : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) (hd : Γ ⊢[PRAAx] dvd q D)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (D*N) b)
    (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (miss : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      lt (pw (Syn.shift p) (entry (Syn.shift E) (var 0))) (Syn.shift N) ⟶
      neg (dvd (Syn.shift q) (pw (Syn.shift p) (entry (Syn.shift E) (var 0))+one)))) :
    Γ ⊢[PRAAx] collisionSum μ p q D places x N b M E r ≐ zero := by
  have bound := collision_cap μ p q D places x N b M E r hq hD hd hx hN hb div cop
  have off := OppositePowerSum.sum_zero_of_no_hit p q N E r miss
  ipra_rw* [off,mul_zero,zero_mul] at bound
  exact le_antisymm bound (zero_le _)

/-- A bound uniform in the length r of the progression. -/
theorem geometric_collision_cap (μ p q D places x N b M s r t : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) (hd : Γ ⊢[PRAAx] dvd q D)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (D*N) b)
    (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (hp : Γ ⊢[PRAAx] le one p) (rate : Γ ⊢[PRAAx] le (succ t) (pw p s)) :
    Γ ⊢[PRAAx] le (t*monus q one*collisionSum μ p q D places x N b M (positiveGaps s r) r)
      (succ t*μ*fact N*(x*b)*liveCount q D M) := by
  have total := collision_cap μ p q D places x N b M (positiveGaps s r) r hq hD hd hx hN hb div cop
  have geometric := OppositePowerSum.geometric p q N t s r hp rate
  ipra_le 𝔞 (t*monus q one)*sl total + 𝔞 (μ*(x*b)*liveCount q D M)*sl geometric

#print axioms live_at
#print axioms collision_fee_cap
#print axioms collision_cap
#print axioms collision_of_no_hit
#print axioms geometric_collision_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
