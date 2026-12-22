import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderWindowProduct
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.ReciprocalWindowProduct

/-! # The prime product as a product of initial segments

For each integer r with `X < r ≤ Y`, take the weighted prime
product through `⌊XY/r⌋`. Multiplying these
initial segments recovers the original product exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowMultiplicity

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP)
open FactorVector (subst_isP)
open PrimeRemainderHarmonicBound (twistedResidue)
open ReciprocalWindow (allowance layer layerInput product_layers_of width)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- This table is independent of the two cutoffs. -/
def primeBase : PTm 2 :=
  let j : PTm 2 := var 0
  let d : PTm 2 := fstT (var 1)
  let q : PTm 2 := sndT (var 1)
  pw j (phi q*isP j*twistedResidue d q j)

theorem prime_base_at (d q j : PTm n) :
    Γ ⊢[PRAAx] inst2 primeBase j (pairT d q) ≐ pw j (phi q*isP j*twistedResidue d q j) := by
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT d q] primeBase ≐ _
  ipra_congr (pw (var 2) (phi (var 1)*isP (var 2)*twistedResidue (var 0) (var 1) (var 2)) : PTm 3)
    with [fst_pair d q,snd_pair d q,.eqRefl j]
    using [primeBase,pw,phi,subst_isP,twistedResidue,subst_eqb,subst_inst2,subst_ap2]

def primeLayers (d q X Y : PTm n) :=
  ap2 (prodF (layer primeBase)) (monus Y X) (layerInput X Y (pairT d q))

theorem prime_product_layers (d q X Y : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (xy : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx] primeProduct d q X Y ≐ primeLayers d q X Y := by
  refine product_layers_of factor primeBase X Y (args d q X Y) (pairT d q) hx xy ?_
  ipra_enter [_hj] using [subst_args,subst_pairT]
  ipra_scope j sh Δ shifting [d,q,X,Y]
  exact (factor_at d' q' X' Y' j).eqTrans
    ((pw_pow j (phi q'*isP j*twistedResidue d' q' j) (width X' Y' j)).eqSymm.eqTrans
      (congrAp2 powF (.eqRefl _) (prime_base_at d' q' j).eqSymm))

def layerBound (d q X Y a m : PTm n) :=
  le (pw Y (X*Y)) (primeLayers d q X Y*pw X (X*Y)*pw two (allowance m Y a))

theorem productBound_of_layers (d q X Y a m : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (xy : Γ ⊢[PRAAx] le X Y)
    (bound : Γ ⊢[PRAAx] layerBound d q X Y a m) :
    Γ ⊢[PRAAx] productBound d q X Y a m :=
  le_congr (.eqRefl _) (congrMul (congrMul (prime_product_layers d q X Y hx xy).eqSymm
    (.eqRefl _)) (.eqRefl _)) bound

#print axioms prime_product_layers
#print axioms productBound_of_layers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowMultiplicity
