import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeCyclicProgram
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeDyadicSlots

/-! # A whole list of cyclic tests before replication

Neither the input matrices nor the divisibility tests depend on the
power used to clear the norm readings.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.CyclicProgram

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalProductValues (slotReadings regular)

variable {Δ : List (Fm PTm 2)} {f x d U e i : PTm 2} {q p D n : PTm 1}

def tests (f x d U e i : PTm 2) (q p D n : PTm 1) :=
  let j : PTm 3 := var 0
  let ℓ : PTm 3 := var 1
  let z : PTm 3 := var 2
  let key := pairT ℓ z
  Fm.all (lt j (Syn.shift (Syn.shift n)) ⟶
    cyclicData ℓ (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift p))
      (Syn.shift d*Syn.shift (Syn.shift D)) (inst2 U j key)
      (inst2 f j (Syn.shift x)) (inst2 i j key) (inst2 e j key))

private theorem at_prime (t : PTm 2) :
    inst2 t (var 1 : PTm 3) (var 2) = Syn.shift t := by
  have h := congrArg (fun b : PTm 2 => Syn.shift b) (inst2_vars t)
  simpa only [Syn.shift,subst_inst2,Syn.subst_var,show (0 : Fin 2).succ = 1 from rfl,
    show (1 : Fin 2).succ = 2 from rfl] using h

theorem slots (P : PTm 1) (hl : Δ ⊢[PRAAx] prime (var 0))
    (hd : Δ ⊢[PRAAx] le one d) (reg : Δ ⊢[PRAAx] regular f (Syn.shift n) x)
    (h : Δ ⊢[PRAAx] tests f x d U e i q p D n) :
    Δ ⊢[PRAAx] (evaluation f x d (Syn.shift P)).slots (action U d (Syn.shift D) (Syn.shift P))
      e (slotReadings f d (Syn.shift P) x) q p n (D*P) := by
  unfold Evaluation.slots
  ipra_enter [hj] with [hl,hd] using [Fermat.subst_prime]
  have t := h.allOpen.wk.impE hj
  have a := observed f x d (Syn.shift D) (Syn.shift P) U e
    (q := Syn.shift (Syn.shift q)) (p := Syn.shift (Syn.shift p)) (z := var 2)
    (j := var 0) (i := inst2 i (var 0) (pairT (var 1) (var 2))) hl
    (by rw [at_prime]; exact hd) (by rw [at_prime,at_prime,at_prime]; exact .andI (reg.allOpen.wk.impE hj) t)
  rw [at_prime,at_prime] at a
  exact a

#print axioms slots

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.CyclicProgram
