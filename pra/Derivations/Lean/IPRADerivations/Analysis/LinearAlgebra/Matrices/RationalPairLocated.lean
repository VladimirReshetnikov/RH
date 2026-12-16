import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairLocations

/-! # A located record supplies a verified pair witness -/

set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 9100

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p : PairData} {X : PTm 2} {H s J P t x y i j k m : PTm n}

private theorem atRecord {w : PTm n} (h : Γ ⊢[PRAAx] p.verified X H s J P t x y)
    (hw : Γ ⊢[PRAAx] lt w J) (ho : Γ ⊢[PRAAx] inst2 p.out w x ≐ i)
    (hj : Γ ⊢[PRAAx] inst2 p.piece w x ≐ j) (hk : Γ ⊢[PRAAx] inst2 p.left w x ≐ k)
    (hm : Γ ⊢[PRAAx] inst2 p.right w x ≐ m) :
    Γ ⊢[PRAAx] p.witness H (inst2 X k (pairT i y)) (inst2 X m (pairT i y)) s P t J x i j k m := by
  have cert := verified_at h hw
  dsimp only at cert
  ipra_rw [ho,hj,hk,hm] at cert using [subst_matchesPair,subst_inst2]
  unfold witness
  refine .orI₂ (.exI w ?_)
  simp only [subst_matchesPair,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  exact cert

theorem witness_of_location (h : Γ ⊢[PRAAx] p.verified X H s J P t x y)
    (loc : Γ ⊢[PRAAx] p.located J x i j k m) :
    Γ ⊢[PRAAx] p.witness H (inst2 X k (pairT i y)) (inst2 X m (pairT i y)) s P t J x i j k m := by
  unfold located at loc
  ipra_rcases loc as ⟨hit⟩ with [h] using [subst_verified,subst_witness,subst_inst2,subst_pairT]
  ipra_rcases hit as ⟨hw,ho,hj,hk,hm⟩
  exact atRecord h hw ho hj hk hm

#print axioms witness_of_location

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData
