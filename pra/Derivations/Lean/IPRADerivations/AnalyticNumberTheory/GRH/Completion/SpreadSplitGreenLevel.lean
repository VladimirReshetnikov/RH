import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitGreenComplement

/-! The degree bound and the coefficient of the complementary
projection at the identity imply the required retained rank. -/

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

theorem level_of_degrees (T Z L : PTm 2) (p r k s A m b d M x : PTm n)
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
    let j := Labels.goodCount (rootTest WordField.evaluation) p (two*r+k) M s z
    let y := pairT d (input p N s u)
    (Γ ⊢[PRAAx] Green.degrees L j x G (pw (Green.staircase p N) s) (pw B s)) →
    (Γ ⊢[PRAAx] Green.complement L j x G P) →
    (Γ ⊢[PRAAx] le (K*K*s*(one+M+two*N)) p) →
    (Γ ⊢[PRAAx] le (block p N*bits (K*K)) s) →
    (Γ ⊢[PRAAx] Phase.tableLaw Z p y) →
    (Γ ⊢[PRAAx] Dilation.raw (character T) Z p r k s y) →
    (Γ ⊢[PRAAx] (splitLevel T p N s (RegularFrame.ideal p N s A m) u).tests b d) := by
  intro N B G u K P H g v z j y deg coeff level places law h
  have hk : Γ ⊢[PRAAx] le one K := by ipra_pos with [hb] using [K,coefficient]
  have wide : Γ ⊢[PRAAx] le (two*s+two*s) p := by
    ipra_le sl level+𝔞 s*(1+𝔞 M+2*𝔞 N)*sl (Common.one_le_mul K K hk hk)+
      𝔞 s*(1+𝔞 M+2*sl hn)
  have hs : Γ ⊢[PRAAx] le (two*s) (pred p) := by
    ipra_le! with [wide,hp.andE₁,Common.pos_of_one_le (le_trans Common.one_le_two hp.andE₁)]
  have f : Γ ⊢[PRAAx] SpreadSingular.field p N :=
    .andI hp.andE₁ (.andI (le_trans Common.one_le_two hn) hp)
  have cost := Green.contribution L p r k s j x hp hn hs deg
  have split := Green.dimension_sum L p N s A m j x f coeff
  refine level_of_prime T Z p r k s A m b d M hp hb hm ?_ level places law h
  ipra_le sl cost with 𝔞 (pw (p*B) s)*natEq split.eqSymm

#print axioms level_of_degrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
