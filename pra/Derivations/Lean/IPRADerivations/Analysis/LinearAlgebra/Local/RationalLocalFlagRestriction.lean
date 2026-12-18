import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalFlagOperator
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInvariantSubspace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLeftInverse
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingRetraction

/-! # Restrict a family of ambient operators to local coordinates

K includes a k-dimensional space into m coordinates, and Q reads
local coordinates. To evaluate the restricted operator Q Aᵢ K on
Q Y it suffices to know K Q Y = Y. No condition on the action on
a complement of the space is required. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalLocalFlag

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_entry)
open RationalFullRankSolver (fullColumns leftInverse left_inverse)
open RationalInvariantSubspace (restrict subst_restrict)
open RationalMatrixAlgebra
open RationalMetricPairing (nonzero_det_of_left_inverse)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A K Q Y E m k d i : PTm n}

private def restrictionBody : PTm 2 :=
  let z := var 1
  let r := sndT (sndT z)
  restrict (fstT z) (fstT (sndT z)) (entry (fstT r) (var 0))
    (fstT (sndT r)) (sndT (sndT r))

def family (K Q A m k : PTm n) :=
  sequence restrictionBody k (pairT K (pairT Q (pairT A (pairT m k))))

ipra_subst family

theorem family_at (K Q A m : PTm n) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] entry (family K Q A m k) i ≐ restrict K Q (entry A i) m k := by
  refine (sequence_decode restrictionBody (x := pairT K (pairT Q (pairT A (pairT m k)))) hi).eqTrans ?_
  ipra_eval [restrictionBody,subst_restrict,subst_entry]

def recovered (K Q Y m k d : PTm n) :=
  matEq Y (matMul K (matMul Q Y k m d) m k d) m d

ipra_subst recovered [subst_matEq,subst_matMul]

theorem coordinate_det (h : Γ ⊢[PRAAx] recovered K Q E m k k)
    (rank : Γ ⊢[PRAAx] fullColumns E m k) :
    Γ ⊢[PRAAx] nonzero (determinant (matMul Q E k m k) k) := by
  let L := leftInverse E m k
  exact nonzero_det_of_left_inverse (matMul L K k m k) _ _
    (matEq_trans (matMul_assoc L K _ k m k k)
      (matEq_trans (matMul_congr_right L k m k (matEq_symm h)) (left_inverse E m k rank)))

theorem family_apply (A : PTm n) (h : Γ ⊢[PRAAx] recovered K Q Y m k d)
    (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] matEq
      (matMul (entry (family K Q A m k) i) (matMul Q Y k m d) k k d)
      (matMul Q (matMul (entry A i) Y m m d) k m d) k d := by
  ipra_rw [family_at K Q A m hi] using [subst_matEq,subst_matMul]
  refine matEq_trans (matMul_assoc Q _ _ k m k d) (matMul_congr_right Q k m d ?_)
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matMul_congr_right _ _ _ _ (matEq_symm h))

def ambientImage (p A Y m k d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    integralRect (Syn.shift p) (matMul (entry (Syn.shift A) (var 0)) (Syn.shift Y)
      (Syn.shift m) (Syn.shift m) (Syn.shift d)) (Syn.shift m) (Syn.shift d))

ipra_subst ambientImage [subst_integralRect,subst_matMul,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem ambientImage_at (h : Γ ⊢[PRAAx] ambientImage p A Y m k d)
    (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] integralRect p (matMul (entry A i) Y m m d) m d := by
  ipra_elim h at i with [hi] using [ambientImage,subst_integralRect,subst_matMul,subst_entry]

theorem family_integral (hp : Γ ⊢[PRAAx] prime p)
    (q : Γ ⊢[PRAAx] integralRect p Q k m)
    (img : Γ ⊢[PRAAx] ambientImage p A K m k k) :
    Γ ⊢[PRAAx] integralOperators p (family K Q A m k) k := by
  unfold integralOperators
  ipra_enter [hi] with [hp,q,img] using [subst_prime,subst_integralRect,subst_ambientImage,
    subst_family,subst_entry]
  ipra_rw [family_at _ _ _ _ hi] using [subst_integralRect]
  exact integralRect_matMul _ _ _ _ _ _ hp q (ambientImage_at img hi)

theorem family_clears (hp : Γ ⊢[PRAAx] prime p)
    (q : Γ ⊢[PRAAx] integralRect p Q k m)
    (h : Γ ⊢[PRAAx] recovered K Q Y m k d)
    (img : Γ ⊢[PRAAx] ambientImage p A Y m k d) :
    Γ ⊢[PRAAx] commonImage p (family K Q A m k) (matMul Q Y k m d) k d := by
  unfold commonImage
  ipra_enter [hi] with [hp,q,h,img] using [subst_prime,subst_integralRect,subst_recovered,
    subst_ambientImage,subst_matMul,subst_family,subst_entry]
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (family_apply _ h hi) (integralRect_matMul _ _ _ _ _ _ hp q (ambientImage_at img hi))

#print axioms coordinate_det
#print axioms family_apply
#print axioms family_integral
#print axioms family_clears

end LeanProofs.IPRA.Analysis.RationalLocalFlag
