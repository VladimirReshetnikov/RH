import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovFixedCount
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovBases

/-! Pair the displaced covector with the short matrix record.
The matrix record is independent of the probe digits. The
covector can occur repeatedly in the list. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def original (p L z i : PTm n) := pairT (quo i (pw p (succ L))) z

def joint (U : PTm 3) (b W A : PTm 2) (p r k z i : PTm n) :=
  let L := r+r
  let N := succ L+k
  record U b p r k (original p L z i) * pw p N + label (repeated W) A p N L z i

def room (p r k : PTm n) := capacity p r k * pw p (succ (r+r)+k)

ipra_subst original
ipra_subst joint
ipra_subst room

theorem joint_lt (U : PTm 3) (b W A : PTm 2) (p r k z i : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt (joint U b W A p r k z i) (room p r k) :=
  Order.mul_add_lt_mul (record_lt _ _ _ _ _ _ hp) (below _ _ _ _ hp)

theorem read_joint (U : PTm 3) (b W A : PTm 2) (p r k z i : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    let N := succ (r+r)+k
    Γ ⊢[PRAAx] quo (joint U b W A p r k z i) (pw p N) ≐ record U b p r k (original p (r+r) z i) ⋏
      rem (joint U b W A p r k z i) (pw p N) ≐ label (repeated W) A p N (r+r) z i := by
  intro N
  have pos := pw_one_le (le_trans Common.one_le_two hp) N
  exact div_mod_unique_at (Common.pos_of_one_le pos) (congrAdd (mul_comm _ _) (.eqRefl _)) (below _ _ _ _ hp)

theorem unjoin (U : PTm 3) (b W A : PTm 2) (p r k z i j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (e : Γ ⊢[PRAAx] joint U b W A p r k z i ≐ joint U b W A p r k z j) :
    let N := succ (r+r)+k
    Γ ⊢[PRAAx] record U b p r k (original p (r+r) z i) ≐ record U b p r k (original p (r+r) z j) ⋏
      label (repeated W) A p N (r+r) z i ≐ label (repeated W) A p N (r+r) z j := by
  intro N
  have a := read_joint U b W A p r k z i hp
  have c := read_joint U b W A p r k z j hp
  exact .andI (a.andE₁.eqSymm.eqTrans ((congrAp2 quoF e (.eqRefl _)).eqTrans c.andE₁))
    (a.andE₂.eqSymm.eqTrans ((congrAp2 remF e (.eqRefl _)).eqTrans c.andE₂))

theorem word_congr (W : PTm 2) (p N x y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] equalMod W p N x y) : Γ ⊢[PRAAx] word W p N x ≐ word W p N y := by
  refine unique p N _ _ zero zero hp (below _ _ _ _ hp) (below _ _ _ _ hp) ?_
  unfold agrees
  ipra_enter [hi] with [hp] using [subst_word]
  ipra_rw [digits_at,digits_at] using [subst_inst2,subst_word]
  exact (read_word _ _ _ _ _ hp hi).eqTrans ((a.allOpen.wk.impE hi).eqTrans (read_word _ _ _ _ _ hp hi).eqSymm)

#print axioms unjoin
#print axioms word_congr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
