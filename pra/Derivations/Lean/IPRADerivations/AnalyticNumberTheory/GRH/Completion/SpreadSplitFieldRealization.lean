import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFieldSelection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFieldDescent

/-! The bounded field search supplies the entire root table,
including a generator and the prime-field coefficient words.
The stopping test is the remaining field existence premise. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular (survivors)
open SpreadDualVolume (dimension)
open SpreadClassPairing (character)
open SpreadLevelScale (coefficient)
open Labels.PrimeFactors (block bits)
open Labels.Primitive (rootTest field_descent)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem level_of_irreducible (T Z : PTm 2) (p r k s A m b d M : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hm : Γ ⊢[PRAAx] le one M) :
    let N := dimension r k
    let B := pw p N
    let G := survivors p N s
    let u := normalizedInput p r k s
    let K := coefficient b
    let R := RegularFrame.size p N s A m
    let H := firstMonicIrreducibleWord p N
    let g := WordField.maximal p N H
    let x := WordField.args p N H g
    let z := pairT (monus B one) x
    let j := Labels.goodCount (rootTest WordField.evaluation) p (two*r+k) M s z
    let y := pairT d (input p N s u)
    (Γ ⊢[PRAAx] lt H B) →
    (Γ ⊢[PRAAx] le (R*pw (p*B) s+G*(j*pw (monus p N) s)) (G*pw (p*B) s)) →
    (Γ ⊢[PRAAx] le (K*K*s*(one+M+two*N)) p) →
    (Γ ⊢[PRAAx] le (block p N*bits (K*K)) s) →
    (Γ ⊢[PRAAx] Phase.tableLaw Z p y) →
    (Γ ⊢[PRAAx] Dilation.raw (character T) Z p r k s y) →
    (Γ ⊢[PRAAx] (splitLevel T p N s (RegularFrame.ideal p N s A m) u).tests b d) := by
  intro N B G u K R H g x z j y stop mass level places law h
  have hn : Γ ⊢[PRAAx] le one N := by ipra_le! using [N,dimension]
  exact level_of_search T Z p r k s A m b d M hp hb hm stop
    (field_descent (valid_of_search hp hn stop) g) mass level places law h

#print axioms level_of_irreducible

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
