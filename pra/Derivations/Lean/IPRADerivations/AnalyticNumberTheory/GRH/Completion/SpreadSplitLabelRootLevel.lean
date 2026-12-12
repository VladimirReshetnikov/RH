import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelRootCount

/-! The split level criterion using an evaluation program E
and a word W for every least unit exponent. The number of
accepted words is computed by bounded search. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular (survivors)
open SpreadDualVolume (dimension)
open SpreadClassPairing (character)
open SpreadLevelScale (coefficient)
open Labels.PrimeFactors (block bits)
open Labels.Primitive (rootTest count_primitive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem level_of_roots (T Z E W : PTm 2) (p r k s A m b d M x : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hm : Γ ⊢[PRAAx] le one M) :
    let N := dimension r k
    let B := pw p N
    let G := survivors p N s
    let u := normalizedInput p r k s
    let K := coefficient b
    let R := RegularFrame.size p N s A m
    let z := pairT (monus B one) x
    let j := Labels.goodCount (rootTest E) p (two*r+k) M s z
    let y := pairT d (input p N s u)
    (Γ ⊢[PRAAx] Labels.Primitive.realizes E W p (monus B one) N x) →
    (Γ ⊢[PRAAx] le (R*pw (p*B) s+G*(j*pw (monus p N) s)) (G*pw (p*B) s)) →
    (Γ ⊢[PRAAx] le (K*K*s*(one+M+two*N)) p) →
    (Γ ⊢[PRAAx] le (block p N*bits (K*K)) s) →
    (Γ ⊢[PRAAx] Phase.tableLaw Z p y) →
    (Γ ⊢[PRAAx] Dilation.raw (character T) Z p r k s y) →
    (Γ ⊢[PRAAx] (splitLevel T p N s (RegularFrame.ideal p N s A m) u).tests b d) := by
  intro N B G u K R z j y gen mass level places law h
  have hn : Γ ⊢[PRAAx] le one N := by ipra_le! using [N,dimension]
  exact level_of_labels T Z (rootTest E) p r k s A m b d M z hp hb hm
    (count_primitive E W p N x hp.andE₁ hn gen) mass level places law h

#print axioms level_of_roots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
