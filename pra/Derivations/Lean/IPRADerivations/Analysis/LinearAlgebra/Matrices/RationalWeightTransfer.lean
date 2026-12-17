import IPRADerivations.Foundations.FiniteKeyFiber
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightRepresentatives

/-! # Stable destinations when the sample changes

For the destination k only the class containing k needs to be
preserved. The actual label and all the other classes may change.
Adding the common screen bit preserves this property. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.WeightRepresentatives

open_ipra
open LeanProofs.IPRA.Foundations.FiniteKeyLookup
  (sameFiber contained transfer transfer_match subst_contained)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {key count A B : PTm 2} {N z i j k l : PTm n}

def included (key : PTm 2) (N k i j z : PTm n) :=
  let x := pairT i z
  let y := pairT j z
  contained key key N x y (inst2 key k x) (inst2 key k y)

ipra_subst included [subst_contained,subst_inst2]

theorem augment_match (h : Γ ⊢[PRAAx] included key N k i j z) (hl : Γ ⊢[PRAAx] lt l N)
    (e : Γ ⊢[PRAAx] inst2 (augmented A B key) l (pairT i z) ≐
      inst2 (augmented A B key) k (pairT i z)) :
    Γ ⊢[PRAAx] inst2 (augmented A B key) l (pairT j z) ≐
      inst2 (augmented A B key) k (pairT j z) := by
  have pair := (augmented_at A B key l i z).eqSymm.eqTrans (e.eqTrans (augmented_at _ _ _ _ _ _))
  have bit := (fst_pair _ _).eqSymm.eqTrans ((congrFst pair).eqTrans (fst_pair _ _))
  have label := (snd_pair _ _).eqSymm.eqTrans ((congrSnd pair).eqTrans (snd_pair _ _))
  exact (augmented_at A B key l j z).eqTrans ((congrPairT bit (transfer h hl label)).eqTrans
    (augmented_at _ _ _ _ _ _).eqSymm)

theorem augment_inclusion (A B : PTm 2) (h : Γ ⊢[PRAAx] included key N k i j z) :
    Γ ⊢[PRAAx] included (augmented A B key) N k i j z := by
  unfold included contained
  ipra_enter [hl,e] with [h] using [subst_included,subst_inst2,subst_pairT]
  exact augment_match h hl e

theorem same_destination (A B : PTm 2)
    (h : Γ ⊢[PRAAx] sameFiber key key N k (pairT i z) (pairT j z))
    (si : Γ ⊢[PRAAx] inst2 count i z ≐ N)
    (sj : Γ ⊢[PRAAx] inst2 count j z ≐ N) (hl : Γ ⊢[PRAAx] lt l N)
    (dest : Γ ⊢[PRAAx] inst2 (representative A B key count) l (pairT i z) ≐ k) :
    Γ ⊢[PRAAx] inst2 (representative A B key count) l (pairT j z) ≐ k := by
  let F := augmented A B key
  have same : Γ ⊢[PRAAx] sameFiber F F N k (pairT i z) (pairT j z) :=
    .andI (augment_inclusion A B h.andE₁) (augment_inclusion A B h.andE₂)
  exact (read A B key l sj).eqTrans
    (transfer_match same hl ((read A B key l si).eqSymm.eqTrans dest))

#print axioms augment_inclusion
#print axioms same_destination

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.WeightRepresentatives
