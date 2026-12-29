import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalAgreement
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearLift

/-! # Two residue products as a common matrix index

The left index records PX and XR. The right index records YP and
RY. For integral inputs these indices coincide precisely when both
intertwining congruences hold. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (matMul subst_matMul integralRect integralRect_matMul)
open RationalMatrixValuation (modAt leftAt rightAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k m X Y P R : PTm n}

def pairLimit (p k m : PTm n) :=
  let N := size (pw p k) m m
  succ (pairT N N)

def forwardKey (p k m P R X : PTm n) :=
  pairT (localPack p k m m (matMul P X m m m)) (localPack p k m m (matMul X R m m m))

def reverseKey (p k m P R Y : PTm n) :=
  pairT (localPack p k m m (matMul Y P m m m)) (localPack p k m m (matMul R Y m m m))

ipra_subst pairLimit [subst_pairT,subst_size,subst_ap2]
ipra_subst forwardKey [subst_pairT,subst_localPack,subst_matMul]
ipra_subst reverseKey [subst_pairT,subst_localPack,subst_matMul]

theorem forwardKey_lt (k m P R X : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] lt (forwardKey p k m P R X) (pairLimit p k m) :=
  Order.lt_succ_of_le (pairT_mono (le_of_lt (localPack_lt _ _ _ _ hp)) (le_of_lt (localPack_lt _ _ _ _ hp)))

theorem reverseKey_lt (k m P R Y : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] lt (reverseKey p k m P R Y) (pairLimit p k m) :=
  Order.lt_succ_of_le (pairT_mono (le_of_lt (localPack_lt _ _ _ _ hp)) (le_of_lt (localPack_lt _ _ _ _ hp)))

theorem keys_match (hp : Γ ⊢[PRAAx] prime p)
    (ip : Γ ⊢[PRAAx] integralRect p P m m) (ir : Γ ⊢[PRAAx] integralRect p R m m)
    (ix : Γ ⊢[PRAAx] integralRect p X m m) (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (e : Γ ⊢[PRAAx] forwardKey p k m P R X ≐ reverseKey p k m P R Y) :
    Γ ⊢[PRAAx] modAt p k (matMul P X m m m) (matMul Y P m m m) m m ⋏
      modAt p k (matMul X R m m m) (matMul R Y m m m) m m :=
  .andI (modAt_of_localPack_eq hp (integralRect_matMul _ _ _ _ _ _ hp ip ix)
      (integralRect_matMul _ _ _ _ _ _ hp iy ip) ((fst_pair _ _).eqSymm.eqTrans e.fstE))
    (modAt_of_localPack_eq hp (integralRect_matMul _ _ _ _ _ _ hp ix ir)
      (integralRect_matMul _ _ _ _ _ _ hp ir iy) ((snd_pair _ _).eqSymm.eqTrans e.sndE))

theorem keys_eq (hp : Γ ⊢[PRAAx] prime p)
    (ip : Γ ⊢[PRAAx] integralRect p P m m) (ir : Γ ⊢[PRAAx] integralRect p R m m)
    (ix : Γ ⊢[PRAAx] integralRect p X m m) (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (go : Γ ⊢[PRAAx] modAt p k (matMul P X m m m) (matMul Y P m m m) m m)
    (back : Γ ⊢[PRAAx] modAt p k (matMul X R m m m) (matMul R Y m m m) m m) :
    Γ ⊢[PRAAx] forwardKey p k m P R X ≐ reverseKey p k m P R Y :=
  congrPairT (localPack_eq_of_modAt hp (integralRect_matMul _ _ _ _ _ _ hp ip ix)
      (integralRect_matMul _ _ _ _ _ _ hp iy ip) go)
    (localPack_eq_of_modAt hp (integralRect_matMul _ _ _ _ _ _ hp ix ir)
      (integralRect_matMul _ _ _ _ _ _ hp ir iy) back)

theorem forwardKey_congr (hp : Γ ⊢[PRAAx] prime p)
    (ip : Γ ⊢[PRAAx] integralRect p P m m) (ir : Γ ⊢[PRAAx] integralRect p R m m)
    (ix : Γ ⊢[PRAAx] integralRect p X m m) (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (e : Γ ⊢[PRAAx] modAt p k X Y m m) :
    Γ ⊢[PRAAx] forwardKey p k m P R X ≐ forwardKey p k m P R Y :=
  congrPairT (localPack_eq_of_modAt hp (integralRect_matMul _ _ _ _ _ _ hp ip ix)
      (integralRect_matMul _ _ _ _ _ _ hp ip iy) (leftAt hp ip e))
    (localPack_eq_of_modAt hp (integralRect_matMul _ _ _ _ _ _ hp ix ir)
      (integralRect_matMul _ _ _ _ _ _ hp iy ir) (rightAt hp e ir))

theorem reverseKey_congr (hp : Γ ⊢[PRAAx] prime p)
    (ip : Γ ⊢[PRAAx] integralRect p P m m) (ir : Γ ⊢[PRAAx] integralRect p R m m)
    (ix : Γ ⊢[PRAAx] integralRect p X m m) (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (e : Γ ⊢[PRAAx] modAt p k X Y m m) :
    Γ ⊢[PRAAx] reverseKey p k m P R X ≐ reverseKey p k m P R Y :=
  congrPairT (localPack_eq_of_modAt hp (integralRect_matMul _ _ _ _ _ _ hp ix ip)
      (integralRect_matMul _ _ _ _ _ _ hp iy ip) (rightAt hp e ip))
    (localPack_eq_of_modAt hp (integralRect_matMul _ _ _ _ _ _ hp ir ix)
      (integralRect_matMul _ _ _ _ _ _ hp ir iy) (leftAt hp ir e))

#print axioms forwardKey_lt
#print axioms reverseKey_lt
#print axioms keys_match
#print axioms keys_eq
#print axioms forwardKey_congr
#print axioms reverseKey_congr

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
