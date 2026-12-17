import IPRADerivations.Combinatorics.WeightedTests.MatrixFirstLine

/-! # The origin always preserves the first line

The relative index of the origin against itself need not literally be
zero. Its action still fixes every bounded vector by the transport law. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G q d f z u j v : PTm n}

namespace ResiduePivot

theorem scaled_one (hq : Γ ⊢[PRAAx] le one q) (hv : Γ ⊢[PRAAx] lt v (pw q d)) :
    Γ ⊢[PRAAx] scaled q d v one ≐ v := by
  refine digit_ext hq (scaled_lt _ _ _ hq) hv ?_
  ipra_enter [hi] with [hq] using [subst_digit,subst_scaled]
  refine (scaled_at _ _ hq hi).eqTrans ?_
  ipra_rw [one_mul] using [rem]
  exact Division.rem_idempotent (Common.pos_of_one_le hq)

end ResiduePivot

namespace Slots

open ResiduePivot (basis_lt matVec_lt scaled_one subst_scaled)

variable {inv A : PTm 2}

theorem relative_origin (hq : Γ ⊢[PRAAx] le one q)
    (id : Γ ⊢[PRAAx] neutral A q d f z)
    (tr : Γ ⊢[PRAAx] transports inv A A G q d f u z)
    (hG : Γ ⊢[PRAAx] le one G) (hj : Γ ⊢[PRAAx] lt j f) (hv : Γ ⊢[PRAAx] lt v (pw q d)) :
    Γ ⊢[PRAAx] valAt A q d (inst2 inv zero (pairT zero u)) j z v ≐ v := by
  have move := regular_right (g := zero) id tr hG hj hv
  exact (neutral_at id hj (matVec_lt _ _ _ _ hq)).eqSymm.eqTrans move

theorem origin_line (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] le one d)
    (id : Γ ⊢[PRAAx] neutral A q d f z)
    (tr : Γ ⊢[PRAAx] transports inv A A G q d f u z)
    (hG : Γ ⊢[PRAAx] le one G) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] inverseLine inv A q d u j z zero := by
  have pos := le_trans Common.one_le_two hq
  have hv : Γ ⊢[PRAAx] lt one (pw q d) :=
    lt_congr (pw_zero q) (.eqRefl _) (basis_lt (j := zero) hq hd)
  refine .exI one ?_
  simp only [Fm.subst_eq,subst_valAt,subst_inst2,subst_pairT,subst_scaled,
    PTm.subst_zero,PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  exact (relative_origin pos id tr hG hj hv).eqTrans (scaled_one pos hv).eqSymm

#print axioms scaled_one
#print axioms relative_origin
#print axioms origin_line

end Slots
end LeanProofs.IPRA.Combinatorics.WeightedTests
