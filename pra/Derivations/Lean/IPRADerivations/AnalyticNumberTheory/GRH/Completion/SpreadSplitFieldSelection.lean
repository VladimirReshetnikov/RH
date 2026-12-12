import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFieldLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Generator

/-! Choose the modulus by irreducibility search and the generator
by the maximum-order program. The only field existence test is
whether the search stops before it exhausts the p^N words. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular (survivors)
open SpreadDualVolume (dimension)
open SpreadClassPairing (character)
open SpreadLevelScale (coefficient)
open Labels.PrimeFactors (block bits)
open Labels.Primitive (rootTest descent)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord first_monic_irreducible_word_passes)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem valid_of_search {p N : PTm n} (hp : Γ ⊢[PRAAx] Primes.prime p) (hn : Γ ⊢[PRAAx] le one N)
    (b : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p N) (pw p N)) :
    Γ ⊢[PRAAx] WordField.valid p N (firstMonicIrreducibleWord p N) :=
  .andI (le_congr (.eqRefl _) (test_of_prime hp).eqSymm (le_refl one))
    (.andI hn (.andI b (first_monic_irreducible_word_passes _ _ b)))

theorem level_of_search (T Z : PTm 2) (p r k s A m b d M : PTm n)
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
    (Γ ⊢[PRAAx] descent p N H g) →
    (Γ ⊢[PRAAx] le (R*pw (p*B) s+G*(j*pw (monus p N) s)) (G*pw (p*B) s)) →
    (Γ ⊢[PRAAx] le (K*K*s*(one+M+two*N)) p) →
    (Γ ⊢[PRAAx] le (block p N*bits (K*K)) s) →
    (Γ ⊢[PRAAx] Phase.tableLaw Z p y) →
    (Γ ⊢[PRAAx] Dilation.raw (character T) Z p r k s y) →
    (Γ ⊢[PRAAx] (splitLevel T p N s (RegularFrame.ideal p N s A m) u).tests b d) := by
  intro N B G u K R H g x z j y stop down mass level places law h
  have hn : Γ ⊢[PRAAx] le one N := by ipra_le! using [N,dimension]
  have field := valid_of_search hp hn stop
  exact level_of_field T Z p r k s A m b d M H g hp hb hm field (WordField.cyclic field)
    down mass level places law h

#print axioms valid_of_search
#print axioms level_of_search

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
