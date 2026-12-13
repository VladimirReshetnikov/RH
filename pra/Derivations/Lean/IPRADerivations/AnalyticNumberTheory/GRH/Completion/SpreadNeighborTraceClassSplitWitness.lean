import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSelected

/-! A closed supply of split trace charts for the ordinary reference. The input to the programs is the near cutoff paired with an arbitrary requested prime floor. -/

set_option autoImplicit false
set_option maxHeartbeats 265000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open Totient (phi)
open SpreadNeighborLinear (contract contract_at summand summand_at)
open SpreadNeighborMatrix (transpose transpose_at)
open SpreadNeighborIntegralBasis (Basis shape data subst_data)
open SpreadNeighborTraceTable (gram address subst_address)
open SpreadNeighborTraceProducts (agrees row subst_agrees)
open SpreadNeighborIntegralResidue (holds subst_holds)

open SpreadNeighborTraceReduction (level level_guards ordinary_lower)
open FinalLevelPlaceCount (fullCount)

def conductor : PTm 1 := level (fstT (var 0))
def atPrime : PTm 1 := choose conductor (sndT (var 0))
def chart : Basis := basis atPrime conductor

theorem conductor_at (x F : PTm n) :
    Γ ⊢[PRAAx] inst1 conductor (pairT x F) ≐ inst1 (level (var 0)) x := by
  unfold conductor
  have e : level (fstT (var 0)) = inst1 (level (var 0)) (fstT (var 0)) := by
    rw [SpreadNeighborTraceReduction.level_at]
    rfl
  rw [e]
  change Γ ⊢[PRAAx] Syn.subst ![pairT x F] (inst1 (level (var 0)) (fstT (var 0))) ≐ _
  simp only [subst_inst1,subst_fstT,Syn.subst_var,Matrix.cons_val_zero]
  ipra_rw [fst_pair] using [subst_inst1]

theorem at_prime (x F : PTm n) :
    Γ ⊢[PRAAx] inst1 atPrime (pairT x F) ≐ choose (inst1 (level (var 0)) x) F := by
  unfold atPrime choose
  simp only [inst1,SpreadNeighborPrime.subst_select,PTm.subst_mul,PTm.subst_num,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero]
  ipra_rw [conductor_at,snd_pair] using [SpreadNeighborPrime.subst_select]
  exact .eqRefl _

theorem witness (x F : PTm n) :
    let y := pairT x F
    let q := inst1 conductor y
    let p := inst1 atPrime y
    Γ ⊢[PRAAx] Primes.prime p ⋏ lt F p ⋏
      shape chart (width q) (p*p) y ⋏
      agrees chart (reference q) (width q) (p*p) zero (fullCount (num 18480) x) y := by
  have h := prime_at_level (Γ := Γ) (var 0) x F
  have g := level_guards (Γ := Γ) (var 0) x
  ipra_rw [← at_prime,← conductor_at x F] at h using [subst_progression,Fermat.subst_prime]
  ipra_rw [← conductor_at x F] at g using [phi,dvd]
  have u := (ordinary_lower g.andE₁ g.andE₂.andE₁).andE₁
  have e := agrees_at atPrime conductor (pairT x F) h.andE₁ u h.andE₂.andE₁
  ipra_rw [← g.andE₂.andE₂] at e using [subst_agrees]
  exact .andI h.andE₁ (.andI h.andE₂.andE₂ (.andI (basis_shape _ _ _) e))

#print axioms witness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
