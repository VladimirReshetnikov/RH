import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitGreenDegree

/-! The normalized identity coefficient for the list of
good tuples suffices at a level prime of dimension at least two.
The degree table and its lower bound are computed internally. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular (survivors)
open SpreadDualVolume (dimension)
open SpreadClassPairing (character)
open SpreadLevelScale (coefficient)
open Labels.PrimeFactors (block bits)
open Labels.Primitive (rootTest)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem level_of_complement (T Z : PTm 2) (p r k s A m b d M : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le two (dimension r k)) :
    let N := dimension r k
    let B := pw p N
    let G := survivors p N s
    let u := normalizedInput p r k s
    let K := coefficient b
    let P := RegularFrame.ideal p N s A m
    let H := firstMonicIrreducibleWord p N
    let g := WordField.maximal p N H
    let v := WordField.args p N H g
    let z := pairT (monus B one) v
    let J := rootTest WordField.evaluation
    let a := Labels.Tuples.params (pw p (succ (two*r+k))) (Labels.data p (two*r+k) M) z
    let j := Labels.Tuples.good Labels.accept J s a
    let x := Green.args p N s a
    let y := pairT d (input p N s u)
    (Γ ⊢[PRAAx] Green.complement (Green.table J) j x G P) →
    (Γ ⊢[PRAAx] le (K*K*s*(one+M+two*N)) p) →
    (Γ ⊢[PRAAx] le (block p N*bits (K*K)) s) →
    (Γ ⊢[PRAAx] Phase.tableLaw Z p y) →
    (Γ ⊢[PRAAx] Dilation.raw (character T) Z p r k s y) →
    (Γ ⊢[PRAAx] (splitLevel T p N s (RegularFrame.ideal p N s A m) u).tests b d) := by
  intro N B G u K P H g v z J a j x y coeff level places law h
  exact level_of_degrees T Z (Green.table J) p r k s A m b d M x hp hb hm hn
    (Green.table_bound J p N s a j hp.andE₁ (le_trans Common.one_le_two hn))
    coeff level places law h

#print axioms level_of_complement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
