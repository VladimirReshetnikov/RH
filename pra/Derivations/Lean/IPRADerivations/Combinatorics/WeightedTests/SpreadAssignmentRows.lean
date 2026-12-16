import IPRADerivations.Combinatorics.WeightedTests.SpreadCoordinatePrefix
import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentTable

/-! # Read every leading block from the same matrix at the selected place -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open ResiduePivot (dot subst_dot matVec subst_matVec matVec_lt matVec_at matrix_prefix
  blockImage subst_blockImage digit_ext subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q d k a b : PTm n}

def rows (R : PTm 2) : PTm 2 :=
  let p := sndT (sndT (var 1))
  let st := fstT (sndT (sndT p))
  let z := sndT (sndT (sndT st))
  inst2 R (var 0) (atRow (fstT (var 1)) (fstT p) z)

theorem rows_at (R : PTm 2) (i s k j M q d z t : PTm n) :
    Γ ⊢[PRAAx] inst2 (rows R) i (pairT s (pairT k (atPlace j M (state q d M z) t))) ≐
      inst2 R i (atRow s j z) := by
  let p := atPlace j M (state q d M z) t
  let u := pairT s (pairT k p)
  change Γ ⊢[PRAAx] Syn.subst ![i,u] (rows R) ≐ _
  simp only [rows,subst_inst2,subst_atRow,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have e : Γ ⊢[PRAAx] sndT (sndT u) ≐ p := (snd_pair s (pairT k p)).sndE
  apply congrInst2 R (.eqRefl i)
  unfold atRow
  have e' : Γ ⊢[PRAAx] sndT (sndT u) ≐ pairT j (pairT M (pairT (pairT q (pairT d (pairT M z))) t)) := e
  exact Common.congrPairT (fst_pair s _) (Common.congrPairT e'.fstE e'.sndE.sndE.fstE.sndE.sndE.sndE)

theorem block_read (R : PTm 2) (s k j M d z t a : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] blockImage (rows R) q k s (atPlace j M (state q d M z) t) a ≐
      matVec R q k a (atRow s j z) := by
  unfold blockImage
  refine digit_ext hq (matVec_lt _ _ _ _ hq) (matVec_lt _ _ _ _ hq) ?_
  ipra_enter [hi] with [hq] using
    [subst_digit,subst_matVec,subst_pairT,subst_atRow,subst_atPlace,subst_state]
  refine (matVec_at _ _ _ hq hi).eqTrans (Prf.eqTrans ?_ (matVec_at _ _ _ hq hi).eqSymm)
  ipra_rw [rows_at R _ _ _ _ _ _ _ _ _] using [subst_dot]

theorem leading_pair (R : PTm 2) (s j M z t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le k d)
    (ha : Γ ⊢[PRAAx] lt a (pw q k)) (hb : Γ ⊢[PRAAx] lt b (pw q k)) :
    Γ ⊢[PRAAx] dot q d b (valAt R q d s j z a) ≐
      dot q k b (blockImage (rows R) q k s (atPlace j M (state q d M z) t) a) := by
  ipra_rw [block_read R _ _ _ _ _ _ _ _ hq] using [subst_dot]
  exact matrix_prefix R _ hq hk hb ha

#print axioms leading_pair

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
