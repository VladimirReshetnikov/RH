import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFieldCover

/-! Use the field evaluation and the bounded word search
in the split level criterion. Only existence of coefficient
words is needed for the conjugate products. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular (survivors)
open SpreadDualVolume (dimension)
open SpreadClassPairing (character)
open SpreadLevelScale (coefficient)
open Labels.PrimeFactors (block bits)
open Labels.Primitive (rootTest polynomial descent realizes_of_descent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem level_of_field (T Z : PTm 2) (p r k s A m b d M H g : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hm : Γ ⊢[PRAAx] le one M) :
    let N := dimension r k
    let B := pw p N
    let G := survivors p N s
    let u := normalizedInput p r k s
    let K := coefficient b
    let R := RegularFrame.size p N s A m
    let x := WordField.args p N H g
    let z := pairT (monus B one) x
    let j := Labels.goodCount (rootTest WordField.evaluation) p (two*r+k) M s z
    let y := pairT d (input p N s u)
    (Γ ⊢[PRAAx] WordField.valid p N H) →
    (Γ ⊢[PRAAx] WordField.generator p N H g) →
    (Γ ⊢[PRAAx] descent p N H g) →
    (Γ ⊢[PRAAx] le (R*pw (p*B) s+G*(j*pw (monus p N) s)) (G*pw (p*B) s)) →
    (Γ ⊢[PRAAx] le (K*K*s*(one+M+two*N)) p) →
    (Γ ⊢[PRAAx] le (block p N*bits (K*K)) s) →
    (Γ ⊢[PRAAx] Phase.tableLaw Z p y) →
    (Γ ⊢[PRAAx] Dilation.raw (character T) Z p r k s y) →
    (Γ ⊢[PRAAx] (splitLevel T p N s (RegularFrame.ideal p N s A m) u).tests b d) := by
  intro N B G u K R x z j y field gen down mass level places law h
  exact level_of_roots T Z WordField.evaluation polynomial p r k s A m b d M x hp hb hm
    (realizes_of_descent field gen down) mass level places law h

#print axioms level_of_field

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
