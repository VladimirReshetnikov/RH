import IPRADerivations.Combinatorics.WeightedTests.MatrixRegularAction

/-! # A pairing-preserving action fixes the dual origin

At the origin each coordinate vector on the original side stays fixed.
Pairing with it reads the same digit before and after the dual action. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open ResiduePivot (dot dot_basis basis_lt digit digit_ext matVec_lt subst_digit subst_dot)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A E : PTm 2} {G q d f z i j v : PTm n}

private theorem read_digit (v : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] rem (dot q d (pw q i) v) q ≐ digit q v i :=
  (congrAp2 remF (dot_basis v hq hi) (.eqRefl _)).eqTrans
    (Division.rem_idempotent (Common.pos_of_two_le hq))

theorem dual_neutral_digit (hq : Γ ⊢[PRAAx] le two q) (hG : Γ ⊢[PRAAx] le one G)
    (id : Γ ⊢[PRAAx] neutral A q d f z) (adj : Γ ⊢[PRAAx] adjointOn A E G q d f z)
    (hj : Γ ⊢[PRAAx] lt j f) (hv : Γ ⊢[PRAAx] lt v (pw q d)) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] digit q (valAt E q d zero j z v) i ≐ digit q v i := by
  have fixed := neutral_at id hj (basis_lt hq hi)
  have e := preserves_pairing (g := zero) (pw q i) (le_trans Common.one_le_two hq) adj hG hj hv
  ipra_rw [fixed] at e using [rem,subst_dot]
  exact (read_digit _ hq hi).eqSymm.eqTrans (e.eqTrans (read_digit _ hq hi))

theorem dual_neutral (hq : Γ ⊢[PRAAx] le two q) (hG : Γ ⊢[PRAAx] le one G)
    (id : Γ ⊢[PRAAx] neutral A q d f z) (adj : Γ ⊢[PRAAx] adjointOn A E G q d f z) :
    Γ ⊢[PRAAx] neutral E q d f z := by
  have pos := le_trans Common.one_le_two hq
  unfold neutral neutralAt
  ipra_enter [hj,hv] with [hq,hG,pos,id,adj] using [subst_neutral,subst_adjointOn,subst_valAt,pw]
  refine digit_ext pos (matVec_lt _ _ _ _ pos) hv ?_
  ipra_enter [hi] with [hq,hG,id,adj,hj,hv] using
    [subst_neutral,subst_adjointOn,subst_valAt,subst_digit,pw]
  exact dual_neutral_digit hq hG id adj hj hv hi

#print axioms dual_neutral

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
