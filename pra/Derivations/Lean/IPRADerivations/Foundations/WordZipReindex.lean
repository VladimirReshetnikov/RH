import IPRADerivations.Foundations.WordZip
import IPRADerivations.Combinatorics.FiniteRetraction
import IPRADerivations.Core.Powers

/-! # Reindex a product of two word intervals by digitwise pairing -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.Foundations.WordZip

open_ipra exports
open FiniteSetExponential (pair_eta fst_lt)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B N i : PTm n}

def params (A B N : PTm n) := pairT (pairT A B) N

def combine : PTm 2 :=
  let A := fstT (fstT (var 1))
  let B := sndT (fstT (var 1))
  let N := sndT (var 1)
  join A B N (quo (var 0) (pw B N)) (rem (var 0) (pw B N))

def separate : PTm 2 :=
  let A := fstT (fstT (var 1))
  let B := sndT (fstT (var 1))
  let N := sndT (var 1)
  high A B N (var 0) * pw B N + low A B N (var 0)

ipra_subst params

theorem combine_at (A B N i : PTm n) :
    Γ ⊢[PRAAx] inst2 combine i (params A B N) ≐
      join A B N (quo i (pw B N)) (rem i (pw B N)) := by
  unfold params
  ipra_eval [combine,subst_join]

theorem separate_at (A B N i : PTm n) :
    Γ ⊢[PRAAx] inst2 separate i (params A B N) ≐
      high A B N i * pw B N + low A B N i := by
  unfold params
  ipra_eval [separate,subst_high,subst_low]

theorem separate_combine (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (hi : Γ ⊢[PRAAx] lt i (pw A N * pw B N)) :
    Γ ⊢[PRAAx] inst2 separate (inst2 combine i (params A B N)) (params A B N) ≐ i := by
  have hp := Common.pos_of_one_le (pw_one_le hb N)
  have hx := fst_lt hp hi
  have hy : Γ ⊢[PRAAx] lt (rem i (pw B N)) (pw B N) := (div_mod_at hp).andE₂
  ipra_rw [combine_at,separate_at] using [subst_inst2]
  exact (congrAdd (congrMul (high_join _ ha hb hx) (.eqRefl _)) (low_join _ ha hb hy)).eqTrans
    (pair_eta hp i).eqSymm

theorem embedding (N : PTm n) (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] embeds combine separate (pw A N * pw B N) (pw A N * pw B N) (params A B N) := by
  unfold embeds
  ipra_enter [hi] with [ha,hb] using [subst_params]
  refine .andI ?_ (separate_combine ha hb hi)
  exact lt_congr (combine_at _ _ _ _).eqSymm (pw_mul_bases _ _ _) (join_lt _ _ _ ha hb)

#print axioms embedding

end LeanProofs.IPRA.Foundations.WordZip
