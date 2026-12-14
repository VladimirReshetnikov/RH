import IPRADerivations.Core.EvalTactics
import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.Foundations.MasterCertificate

/-! # Tables of additive inverses modulo a positive modulus

Each row stores `m` minus the corresponding residue. A zero residue
therefore gives `m`, which is congruent to zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.OppositeResidues

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def oppositeBody : PTm 2 :=
  let m := fstT (var 1)
  monus m (rem (entry (sndT (var 1)) (var 0)) m)

def oppositeTable (m t K : PTm n) := sequence oppositeBody t (pairT m K)
ipra_subst oppositeTable [subst_sequence]

theorem opposite_at (m t K j : PTm n) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] entry (oppositeTable m t K) j ≐ monus m (rem (entry K j) m) := by
  refine (sequence_decode oppositeBody hj).eqTrans ?_
  ipra_eval [oppositeBody,monus,rem,subst_entry]

theorem same_residue (m t K j : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] rem (entry (oppositeTable m t K) j + entry K j) m ≐ zero := by
  have pos := Common.pos_of_one_le hm
  have d := div_mod_at (x := entry K j) pos
  refine (div_mod_unique_at (q := succ (quo (entry K j) m)) (r := zero) pos ?_ hm).andE₂
  ipra_lc natEq (opposite_at m t K j hj) + natEq d.andE₁ - natEq (eq_add_of_le (le_of_lt d.andE₂))

theorem other_residue (m t K j v : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hj : Γ ⊢[PRAAx] lt j t)
    (hne : Γ ⊢[PRAAx] neg (rem (entry K j) m ≐ rem (entry K v) m)) :
    Γ ⊢[PRAAx] neg (rem (entry (oppositeTable m t K) j + entry K v) m ≐ zero) := by
  have same := same_residue m t K j hm hj
  exact .impI (hne.wk.impE (rem_of_balanced_add (Common.pos_of_one_le hm.wk)
    (add_comm _ _) (add_comm _ _) (.eqRefl _) (same.wk.eqTrans Prf.hyp0.eqSymm)))

theorem opposite_residue (m t K j a : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hj : Γ ⊢[PRAAx] lt j t)
    (he : Γ ⊢[PRAAx] rem (a + entry K j) m ≐ zero) :
    Γ ⊢[PRAAx] rem a m ≐ rem (entry (oppositeTable m t K) j) m :=
  rem_of_balanced_add (Common.pos_of_one_le hm) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (he.eqTrans (same_residue m t K j hm hj).eqSymm)

#print axioms opposite_at
#print axioms same_residue
#print axioms other_residue
#print axioms opposite_residue

end LeanProofs.IPRA.Foundations.OppositeResidues
