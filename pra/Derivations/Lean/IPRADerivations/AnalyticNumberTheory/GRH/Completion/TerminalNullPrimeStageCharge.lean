import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.ScaledCharge
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCollisionCap

/-! # A prime budget with no sum over pairs of labels

The branch fixes the step and the exact geometric ratio. Clearing
the collision charge requires only the additional factor q − 1.
The price keeps one signed ceiling for all terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.GradedExponential (clear_rate scaled_charge)
open LeanProofs.IPRA.Foundations.SignedFloor (zceil)
open LiftSubst.Theta (CurveBranch)
open ExponentialScales (inert_square inert_degree ramifiedDegree)

variable {k : ℕ} {Γ : List (Fm PTm k)}

theorem LiftSubst.Theta.CurveBranch.ratio (s : CurveBranch) (p : PTm k)
    (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] le one s.step ⋏ le one (s.rate p) ⋏
      s.denominator p*s.step ≐ two*s.rate p ⋏ succ (s.rate p) ≐ pw p s.step := by
  cases s with
  | inert => exact .andI Common.one_le_two (.andI (le_trans Common.one_le_two (inert_degree p hp.andE₁))
      (.andI (mul_comm _ _) ((inert_square p hp).eqTrans (Common.pw_two p).eqSymm)))
  | ramified =>
    have pos := le_trans Common.one_le_two hp.andE₁
    refine .andI (le_refl _) (.andI (Common.one_le_monus_of_lt one p hp.andE₁) (.andI ?_ ?_))
    · dsimp only [CurveBranch.denominator,CurveBranch.step,CurveBranch.rate,ramifiedDegree]
      ipra_ring
    · dsimp only [CurveBranch.step,CurveBranch.rate]
      ipra_rw [pw_one]
      ipra_lc -natEq (eq_add_of_le pos)

namespace PrimeStage

variable (a : PrimeStage k)

def chargeCap :=
  let I := a.branch.rate a.p
  succ I*two*(fact a.N*(a.x*a.b)*liveCount a.q a.D a.marks)

def geometricLower (T cost w : PTm k) :=
  let L := monus a.q one
  let A := two*fact a.N*a.branch.denominator a.p
  zceil (ZT.ofNat L*a.countedAllowance T zero - ZT.ofNat a.chargeCap) (L*A) -
    ZT.ofNat (w+cost)

theorem collision_charge (ok : Γ ⊢[PRAAx] a.valid)
    (hq : Γ ⊢[PRAAx] le one a.q) (hd : Γ ⊢[PRAAx] dvd a.q a.D) :
    Γ ⊢[PRAAx] le (monus a.q one*a.branch.denominator a.p*a.collisions) a.chargeCap := by
  unfold valid at ok
  ipra_rcases ok as ⟨hp,nd,hD,hx,hN,hb,div,_⟩
  have ratio := (a.branch.ratio a.p hp).andE₂
  have bound := geometric_collision_cap a.branch.step a.p a.q a.D a.places a.x a.N a.b a.marks
    a.branch.step (succ a.t) (a.branch.rate a.p) hq hD hd hx hN hb div (gcd_prime hp nd)
    (le_trans Common.one_le_two hp.andE₁) (le_congr ratio.andE₂.andE₂.eqSymm (.eqRefl _) (le_refl _))
  exact clear_rate ratio.andE₁ ratio.andE₂.andE₁ (le_congr (.eqRefl _) (by ipra_ring) bound)

theorem geometric_lower_le (T cost w : PTm k) (ok : Γ ⊢[PRAAx] a.valid)
    (hq : Γ ⊢[PRAAx] le two a.q) (hd : Γ ⊢[PRAAx] dvd a.q a.D)
    (far : Γ ⊢[PRAAx] le a.N (pw a.p (succ (a.branch.step*T)))) :
    Γ ⊢[PRAAx] zle (a.geometricLower T cost w) (a.lower cost w) := by
  have cap := a.collision_charge ok (le_trans Common.one_le_two hq) hd
  have den := (a.branch.scale_laws a.p ok.andE₁).andE₂.andE₁
  have pos := Common.one_le_mul _ _ (Common.one_le_two (Γ := Γ)) (Common.one_le_of_pos (Primes.fact_pos a.N))
  refine IntOrder.zle_trans ?_ (a.counted_lower_le T a.collisions cost w ok far (le_refl _))
  exact IntOrder.zle_add (scaled_charge (Common.one_le_monus_of_lt one a.q hq)
    (Common.one_le_mul _ _ pos den) cap) (IntOrder.zle_refl _)

/-- The recorded length always supplies a cutoff, independently of the branch. -/
theorem geometric_lower (cost w : PTm k) (ok : Γ ⊢[PRAAx] a.valid)
    (hq : Γ ⊢[PRAAx] le two a.q) (hd : Γ ⊢[PRAAx] dvd a.q a.D) :
    Γ ⊢[PRAAx] zle (a.geometricLower a.t cost w) (a.lower cost w) := by
  apply a.geometric_lower_le a.t cost w ok hq hd
  unfold valid at ok
  ipra_rcases ok as ⟨hp,_,_,_,_,_,_,_,_,_,far,_⟩
  have step := (a.branch.ratio a.p hp).andE₁
  have length := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right a.t step)
  exact le_trans far (pw_le_pw_exp (le_trans Common.one_le_two hp.andE₁) (Common.succ_le_succ length))

#print axioms CurveBranch.ratio
#print axioms collision_charge
#print axioms geometric_lower_le
#print axioms geometric_lower

end PrimeStage
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
