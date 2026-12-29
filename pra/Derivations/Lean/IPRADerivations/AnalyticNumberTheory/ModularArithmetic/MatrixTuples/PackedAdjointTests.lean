import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedAdjointIndex
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKeyProducts

/-! # Reading the two identity tests in the same frame

The conjugate transpose in frame coordinates fixes both
scaling matrices. It therefore exchanges the two tests at
every bounded residue, including singular residues. -/

set_option autoImplicit false
set_option maxHeartbeats 891000
set_option maxRecDepth 20200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (integralRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k m J H P R X : PTm n}

theorem adjoint_key_eqb (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (ip : Γ ⊢[PRAAx] integralRect p P m m) (ir : Γ ⊢[PRAAx] integralRect p R m m)
    (b : Γ ⊢[PRAAx] basisChange (pw p k) m J H)
    (fp : Γ ⊢[PRAAx] adjoint (pw p k) m J H (localPack p k m m P) ≐ localPack p k m m P)
    (fr : Γ ⊢[PRAAx] adjoint (pw p k) m J H (localPack p k m m R) ≐ localPack p k m m R)
    (hx : Γ ⊢[PRAAx] lt X (size (pw p k) m m)) :
    let q := pw p k
    let l := fun i => forwardKey p k m P R (rationalLift q m m i)
    let r := fun i => reverseKey p k m P R (rationalLift q m m i)
    Γ ⊢[PRAAx] eqb (r (adjoint q m J H X)) (r (unit q m)) ≐ eqb (l X) (l (unit q m)) := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hy := adjoint_lt m J H X (le_trans Common.one_le_two hq)
  exact ipra_chain [Common.congrEqb (reverseKey_lift hp ip ir hy) (reverseKey_unit hp hk ip ir),
    adjoint_index_eqb X hq b fp fr,
    ← Common.congrEqb (forwardKey_lift hp ip ir hx) (forwardKey_unit hp hk ip ir)]

#print axioms adjoint_key_eqb

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
