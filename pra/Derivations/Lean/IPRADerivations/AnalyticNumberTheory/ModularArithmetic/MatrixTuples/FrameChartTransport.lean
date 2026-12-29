import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameChartMass
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLeftPermutation

/-! # Transporting destination counts between charts

A left inverse of D makes Z ↦ D Z a permutation of the packed columns.
It suffices to identify the destinations on nonzero columns because
both charts omit zero from their counts. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (identifies_sum subst_embeds)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g : PTm 2} {p t b y w D E Z : PTm n}

def chartTransport (g : PTm 2) (p t y w D E : PTm n) :=
  mul p t t t E D ≐ unit p t ⋏
  Fm.all (lt (var 0) (pw (Syn.shift p) (Syn.shift t)) ⟶ neg (var 0 ≐ zero) ⟶
    inst2 g (mul (Syn.shift p) (Syn.shift t) (Syn.shift t) one (Syn.shift D) (var 0))
      (Syn.shift w) ≐ inst2 g (var 0) (Syn.shift y))

ipra_subst chartTransport [Syn.subst_shift,Syn.shift_subst,subst_mul,subst_unit,subst_inst2]

theorem chartTransport_at (h : Γ ⊢[PRAAx] chartTransport g p t y w D E)
    (hz : Γ ⊢[PRAAx] lt Z (pw p t)) (nz : Γ ⊢[PRAAx] neg (Z ≐ zero)) :
    Γ ⊢[PRAAx] inst2 g (mul p t t one D Z) w ≐ inst2 g Z y := by
  have v := h.andE₂
  ipra_elim v at Z with [hz,nz] using [subst_mul,subst_inst2]

theorem left_mul_nonzero (hp : Γ ⊢[PRAAx] le two p)
    (inv : Γ ⊢[PRAAx] mul p t t t E D ≐ unit p t)
    (hz : Γ ⊢[PRAAx] lt Z (size p t b)) (nz : Γ ⊢[PRAAx] neg (Z ≐ zero)) :
    Γ ⊢[PRAAx] neg (mul p t t b D Z ≐ zero) := by
  have fix := left_restore hp inv hz
  refine .impI (nz.wk.impE (fix.wk.eqSymm.eqTrans ?_))
  exact (mul_eq _ _ _ _ (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _ _ _ _ (le_trans Common.one_le_two hp.wk))

theorem chartTransport_bit (k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] chartTransport g p t y w D E) (hz : Γ ⊢[PRAAx] lt Z (pw p t)) :
    Γ ⊢[PRAAx] inst2 (destinationBit g) Z (pairT y k) ≐
      inst2 (destinationBit g) (mul p t t one D Z) (pairT w k) := by
  ipra_cases eq_or_ne Z zero as [e,nz] with [hp,h,hz]
  · have dz := (mul_eq p t t one (.eqRefl D) e).eqTrans
      (mul_zero _ _ _ _ (le_trans Common.one_le_two hp))
    exact ipra_chain [congrInst2 _ e (.eqRefl _), destinationBit_zero g y k,
      ← destinationBit_zero g w k, congrInst2 _ dz.eqSymm (.eqRefl _)]
  have dn := left_mul_nonzero (b := one) hp h.andE₁
    (lt_congr (.eqRefl _) (Common.pw_one (pw p t)).eqSymm hz) nz
  exact ipra_chain [destinationBit_nonzero g y k nz,
    Common.congrEqb (chartTransport_at h hz nz).eqSymm (.eqRefl k),
    ← destinationBit_nonzero g w k dn]

theorem chartTransport_count (k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] chartTransport g p t y w D E) :
    Γ ⊢[PRAAx] chartCount g p t y k ≐ chartCount g p t w k := by
  have emb := left_embeds one hp h.andE₁
  unfold size at emb
  ipra_rw [Common.pw_one (pw p t)] at emb using [subst_embeds]
  unfold chartCount
  refine identifies_sum (.andI emb ?_)
  ipra_enter [hz] with [hp,h] using [subst_chartTransport,subst_leftData,subst_inst2]
  exact (chartTransport_bit _ hp h hz).eqTrans
    (congrInst2 _ (leftPerm_at _ _ _ _ _ _).eqSymm (.eqRefl _))

#print axioms chartTransport_at
#print axioms left_mul_nonzero
#print axioms chartTransport_bit
#print axioms chartTransport_count

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
