import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelRank

/-! Give the level criterion with the actual count of
good tuples. The two numerical tests are a prime size
bound and a minimum number of places. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular (survivors)
open SpreadDualVolume (dimension)
open SpreadClassPairing (character)
open SpreadLevelScale (coefficient)
open Labels.PrimeFactors (block bits bits_bound)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem room (p K N M s : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one K)
    (hn : Γ ⊢[PRAAx] le one N) (hm : Γ ⊢[PRAAx] le one M)
    (level : Γ ⊢[PRAAx] le (K*K*s*(one+M+two*N)) p)
    (places : Γ ⊢[PRAAx] le (block p N*bits (K*K)) s) :
    Γ ⊢[PRAAx] le N p ⋏ le (two*s) (pred p) := by
  have hs : Γ ⊢[PRAAx] le one s :=
    le_trans (by ipra_pos with [hn] using [block,bits]) places
  have paid : Γ ⊢[PRAAx] le (s*(one+M+two*N)) p := by
    have sq := Common.one_le_mul K K hk hk
    ipra_le sl level+𝔞 s*(1+𝔞 M+2*𝔞 N)*sl sq
  have high : Γ ⊢[PRAAx] le (one+M+two*N) p := by
    ipra_le sl paid+(1+𝔞 M+2*𝔞 N)*sl hs
  have wide : Γ ⊢[PRAAx] le (succ (two*s)) p := by
    ipra_le sl paid+𝔞 s*sl hm+2*𝔞 s*sl hn+2*sl hs+1
  have e := Common.pos_of_one_le (le_trans Common.one_le_two hp)
  exact .andI (by ipra_le! with [high]) (by ipra_le! with [wide,e])

theorem level_of_labels (T Z J : PTm 2) (p r k s A m b d M z : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hm : Γ ⊢[PRAAx] le one M) :
    let N := dimension r k
    let B := pw p N
    let G := survivors p N s
    let u := normalizedInput p r k s
    let K := coefficient b
    let R := RegularFrame.size p N s A m
    let j := Labels.goodCount J p (two*r+k) M s z
    let y := pairT d (input p N s u)
    (Γ ⊢[PRAAx] le (phi (monus B one)) (N*SpreadSingular.size J B z)) →
    (Γ ⊢[PRAAx] le (R*pw (p*B) s+G*(j*pw (monus p N) s)) (G*pw (p*B) s)) →
    (Γ ⊢[PRAAx] le (K*K*s*(one+M+two*N)) p) →
    (Γ ⊢[PRAAx] le (block p N*bits (K*K)) s) →
    (Γ ⊢[PRAAx] Phase.tableLaw Z p y) →
    (Γ ⊢[PRAAx] Dilation.raw (character T) Z p r k s y) →
    (Γ ⊢[PRAAx] (splitLevel T p N s (RegularFrame.ideal p N s A m) u).tests b d) := by
  intro N B G u K R j y prim mass level places law h
  have hk : Γ ⊢[PRAAx] le one K := by ipra_pos with [hb] using [K,coefficient]
  have hn : Γ ⊢[PRAAx] le one N := by ipra_le! using [N,dimension]
  have fit := room p K N M s hp.andE₁ hk hn hm level places
  have dims : Γ ⊢[PRAAx] N ≐ succ (two*r+k) := by unfold N dimension; ipra_ring
  have width := fit.andE₁
  unfold B at prim mass
  ipra_rw [dims] at width
  ipra_rw [dims] at prim using [Totient.phi,subst_ap1,SpreadSingular.subst_size]
  ipra_rw [dims] at mass
  ipra_rw [dims] at level
  ipra_rw [dims] at places using [Labels.PrimeFactors.subst_block]
  have cap := Labels.rank_bound J p (two*r+k) M s z G R K _ hp width hm prim mass level
    (bits_bound _ (Common.one_le_mul _ _ hk hk)) places
  exact level_of_generators T Z p r k s A m b d hp fit.andE₂ cap law h

#print axioms level_of_labels

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
