import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMarkedSavingSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSurchargeSum
import IPRADerivations.Foundations.SignedNetBudget

/-! # A prime budget using counts of marks and active powers

A short prefix of the gap table pays for both offsets. Only two
unmarked labels in the distinguished class can incur the remaining
charge. The first power saves a full factorial multiple on each
marked label of that class, including when the prime is the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (positiveGaps)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.GradedExponential (netAllowance net_allowance_mono)
open LeanProofs.IPRA.Foundations.NaturalMinimum (minimum)
open LeanProofs.IPRA.Foundations.SignedFloor (zceil)
open LeanProofs.IPRA.Foundations.SignedNetBudget (zceil_mono)
open LeanProofs.IPRA.Signum (sg)
open PrimeRemainderPlaceWeights (offWeight)
open TerminalLocalPrimeGain (multiplicity)
open TerminalNullChoice (inert_multiplicity ramified_multiplicity)
open TerminalNullChoice.Stage (boxOffset columnOffset)
open TerminalOriginalPrimeGainSum (gainNumerator subst_multiplicity)
open Totient (phi)

variable {k : ℕ} {Γ : List (Fm PTm k)} (a : PrimeStage k)

theorem rate_eq_step (branch : Γ ⊢[PRAAx] a.branchCondition) :
    Γ ⊢[PRAAx] multiplicity a.d a.p one ≐ a.branch.step := by
  obtain ⟨s,d,p,q,D,places,x,N,b,m,h,j,g,M,t⟩ := a
  cases s with
  | ramified => exact ramified_multiplicity zero branch.andE₁
  | inert =>
    have eq := inert_multiplicity (d := d) (p := p) zero branch.andE₁ branch.andE₂
    ipra_rw [mul_zero] at eq using [subst_multiplicity]
    exact eq

def collisions :=
  collisionSum a.branch.step a.p a.q a.D a.places a.x a.N a.b a.marks
    (positiveGaps a.branch.step (succ a.t)) (succ a.t)

/-- T bounds the number of powers below N and U bounds the remaining charge. -/
def countedAllowance (T U : PTm k) :=
  let μ := a.branch.step
  let B := columnOffset a.m a.h a.j a.g
  let H := boxOffset a.m a.h a.j a.g
  let Q := phi a.D
  let W := residueWeights a.D a.places a.x a.N a.b
  let G := gainNumerator a.d a.p a.q a.D a.places a.x a.N a.b one a.m
  let S := sg (monus (succ a.N) a.p)*(μ*fact a.N*offWeight a.x a.N a.b*markedCount a.q a.D a.marks)
  let V := μ*fact a.N*minimum (succ a.t) T*Q*(B+H) + U
  netAllowance (a.branch.denominator a.p) (a.branch.rate a.p) (a.branch.scale a.p)
    (two*fact a.N) G S V (columnTotal W B Q) a.exceptional

def countedLower (T U cost w : PTm k) :=
  zceil (a.countedAllowance T U) (two*fact a.N*a.branch.denominator a.p) - ZT.ofNat (w+cost)

theorem counted_allowance_le (T U : PTm k) (ok : Γ ⊢[PRAAx] a.valid)
    (far : Γ ⊢[PRAAx] le a.N (pw a.p (succ (a.branch.step*T))))
    (coll : Γ ⊢[PRAAx] le a.collisions U) :
    Γ ⊢[PRAAx] zle (a.countedAllowance T U) a.allowance := by
  unfold valid at ok
  ipra_rcases ok as ⟨hp,nd,hD,hx,hN,hb,div,_,_,_,_,branch⟩
  have pos := le_trans Common.one_le_two hp.andE₁
  have cop := gcd_prime hp nd
  have rate := a.rate_eq_step branch
  let B := columnOffset a.m a.h a.j a.g
  let H := boxOffset a.m a.h a.j a.g
  have save := positive_saving_bound a.d a.p a.q a.D a.places a.x a.N a.b a.marks a.m B H
    a.branch.step a.t pos hD hx hN hb div cop
  have pay := positive_surcharge_bound a.d a.p a.q a.D a.places a.x a.N a.b a.marks a.m B H
    a.branch.step (succ a.t) T pos hD hx hN hb div cop far
  dsimp only at save pay
  ipra_rw [rate] at save
  ipra_rw* [rate] at pay using [subst_collisionSum]
  exact net_allowance_mono save (le_trans pay (add_le_add_left _ coll))

theorem counted_lower_le (T U cost w : PTm k) (ok : Γ ⊢[PRAAx] a.valid)
    (far : Γ ⊢[PRAAx] le a.N (pw a.p (succ (a.branch.step*T))))
    (coll : Γ ⊢[PRAAx] le a.collisions U) :
    Γ ⊢[PRAAx] zle (a.countedLower T U cost w) (a.lower cost w) := by
  have sc := (a.branch.scale_laws a.p ok.andE₁).andE₂
  have pos := Common.one_le_mul _ _ (Common.one_le_two (Γ := Γ)) (Common.one_le_of_pos (Primes.fact_pos a.N))
  exact IntOrder.zle_add (zceil_mono _ (Common.one_le_mul _ _ pos sc.andE₁)
    (a.counted_allowance_le T U ok far coll)) (IntOrder.zle_refl _)

#print axioms rate_eq_step
#print axioms counted_allowance_le
#print axioms counted_lower_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage
