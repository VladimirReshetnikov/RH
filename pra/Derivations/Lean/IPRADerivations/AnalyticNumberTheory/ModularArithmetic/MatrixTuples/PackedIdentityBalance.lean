import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTranslatedMass
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKeyBalance

/-! # Testing raw balance by sums at the identity

For each code in a selected chart, the two identity tests are
fixed. Only the arguments of the signed weights change with the
code and its partner. This criterion is equivalent to raw balance. -/

set_option autoImplicit false
set_option maxHeartbeats 1420000
set_option maxRecDepth 25100

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (isEq subst_isEq eq_of_isEq_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2}
  {p a m i r L x j U : PTm n}

def identityBalance (W : PTm 2) (p a m h z j w : PTm n) :=
  let P := Syn.shift p
  let A := Syn.shift a
  let M := Syn.shift m
  let H := Syn.shift h
  let Z := Syn.shift z
  let Y := keyPartner P A M H Z (var 0)
  Fm.all (lt (var 0) (keyCount P A M H) ⟶
    isEq (localPack P (A+pieceDepth A) M M (keyMatrix P A M H (var 0))) (Syn.shift j) ≐ one ⟶
    identityMass sourceTag W P A M H Z (Syn.shift w) (var 0) ≐
      identityMass targetTag W P A M H Z (Syn.shift w) Y)

ipra_subst identityBalance [Syn.shift_subst,Syn.subst_shift,subst_keyPartner,subst_keyCount,subst_isEq,
  subst_localPack,subst_pieceDepth,subst_keyMatrix,subst_identityMass,subst_ap2]

theorem chartHit.balance_iff (W : PTm 2) (h w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (hit : Γ ⊢[PRAAx] chartHit F G B p a m L x U i r j) :
    Γ ⊢[PRAAx] Fm.iff (balancedKeys W p a m h (fstT r) j w) (identityBalance W p a m h (fstT r) j w) := by
  refine .andI ?_ ?_ <;> ipra_enter [bal] with [hp,tab,hi,hit]
  all_goals
    dsimp only [identityBalance,balancedKeys]
    ipra_enter [hx,code] with [hp,tab,hi,hit,bal] using [Fermat.subst_prime,subst_splitIntegrals,
      subst_balancedKeys,subst_identityBalance,subst_chartHit,subst_fstT,subst_keyCount,subst_isEq,
      subst_localPack,subst_pieceDepth,subst_keyMatrix,subst_identityMass,subst_keyPartner,
      subst_ap2,subst_keySum,subst_pieceSource,subst_signatureDepth]
    ipra_scope X _ _ shifting [w]
    ipra_specialize bal at X as e with [hx,code] using [balancedKeys,identityBalance,subst_keyCount,
      subst_isEq,subst_localPack,subst_pieceDepth,subst_keyMatrix,subst_identityMass,subst_keyPartner,
      subst_ap2,subst_keySum,subst_pieceSource,subst_signatureDepth]
    have f := chartHit.identitySums W w' hp tab hi hit hx (eq_of_isEq_one code)
  · exact ipra_chain [← f.andE₁,e,f.andE₂]
  · exact ipra_chain [f.andE₁,e,← f.andE₂]

#print axioms chartHit.balance_iff

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
