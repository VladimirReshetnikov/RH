import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCharacteristicClasses
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKeyMaps

/-! # Grouping an expanded sum by residue code before signature

The code at signature depth determines the signature index of each
integral matrix. The second grouping reads a canonical lift of the
code and uses the same index for every summand in the fibre. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 29800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalFiberSum (refinesGrouping grouped)

variable {n : ℕ} {Γ : List (Fm PTm n)} {K C R : PTm 2} {p m N M u : PTm n}

def codeTag (K : PTm 2) : PTm 2 :=
  let args := fstT (var 1)
  let t := fstT args
  let p := fstT (fstT t)
  let a := sndT (fstT t)
  let m := fstT (sndT t)
  let h := sndT (sndT t)
  localPack p (signatureDepth a m h) m m (inst2 K (var 0) (sndT (sndT args)))

theorem codeTag_at (K : PTm 2) (p a m h L z u w i : PTm n) :
    Γ ⊢[PRAAx] inst2 (codeTag K) i (pairT (filterArgs p a m h L z u) w) ≐
      localPack p (signatureDepth a m h) m m (inst2 K i u) := by
  ipra_eval! [codeTag,filterArgs,subst_localPack,subst_signatureDepth,subst_inst2]

def deepTag (G : PTm 2) : PTm 2 :=
  let args := fstT (sndT (var 1))
  let t := fstT args
  let p := fstT (fstT t)
  let a := sndT (fstT t)
  let m := fstT (sndT t)
  let h := sndT (sndT t)
  let v := fstT (sndT args)
  signatureIndex G p a m h (fstT v) (sndT v) (keyMatrix p a m h (var 0))

theorem deepTag_at (G : PTm 2) (p a m h L z N u w j : PTm n) :
    Γ ⊢[PRAAx] inst2 (deepTag G) j (pairT N (pairT (filterArgs p a m h L z u) w)) ≐
      signatureIndex G p a m h L z (inst2 deepLifts j (listedLiftArgs p a m h)) := by
  ipra_rw [deepLifts_at_signature] using [subst_signatureIndex]
  ipra_eval! [deepTag,filterArgs,keyMatrix,subst_signatureIndex,subst_rationalLift,
    subst_signatureDepth,subst_ap2]

theorem characteristicClasses.codes (G : PTm 2) (a h L z w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (c : Γ ⊢[PRAAx] characteristicClasses K C R p m N M u) :
    Γ ⊢[PRAAx] refinesGrouping (codeTag K) (signatureTag G K) (deepTag G)
      N (keyCount p a m h) (pairT (filterArgs p a m h L z u) w) := by
  unfold refinesGrouping
  ipra_enter [hi] with [hp] using [Fermat.subst_prime,subst_inst2,subst_filterArgs,subst_pairT,subst_keyCount]
  ipra_scope i sh Δ shifting [p,a,m,h,L,z,u,w]
  have ia := (c.allOpen.wk.impE hi).andE₂.andE₁
  have e := codeTag_at (Γ := Δ) K p' a' m' h' L' z' u' w' i
  refine .andI (lt_congr e.eqSymm (.eqRefl _) (localPack_lt _ _ _ _ hp)) ?_
  ipra_rw [e,signatureTag_at,deepTag_at] using [subst_inst2]
  exact (signatureIndex.at_code G a' h' L' z' hp ia).eqSymm

theorem characteristicClasses.regroupCodes (G W : PTm 2) (a h L z w j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (c : Γ ⊢[PRAAx] characteristicClasses K C R p m N M u) :
    let y := pairT N (pairT (filterArgs p a m h L z u) w)
    Γ ⊢[PRAAx] inst2 (signatureSums G K W) j y ≐
      inst2 (grouped (deepTag G) (grouped (codeTag K) (tagWeight W)))
        j (pairT (keyCount p a m h) y) :=
  RationalFiberSum.regroup _ j (characteristicClasses.codes G a h L z w hp c)

#print axioms codeTag_at
#print axioms deepTag_at
#print axioms characteristicClasses.codes
#print axioms characteristicClasses.regroupCodes

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
