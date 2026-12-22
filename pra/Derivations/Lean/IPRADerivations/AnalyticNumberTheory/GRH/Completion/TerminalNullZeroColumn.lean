import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceZero
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullIncidenceMatrix

/-! # The directed column at exponent zero

Sum the unscaled deductions over the sites, then recover their
common factor `p^J` in the directed matrix. The number of sites
can be zero. The column estimate needs only opposite labels
modulo the base modulus and upper bounds on the actual tables. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open ModularArithmetic.OppositeResidueLists (minusList subst_minusList)
open PrimeRemainderPlaceWeights (offWeight subst_offWeight off_le zeroAllowance
  subst_zeroAllowance allowance_le)
open TerminalNullChoice (deduction subst_deduction siteCaps subst_siteCaps zero_deduction)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def zeroCharge (M K R n s : PTm k) :=
  let t := entry R s
  deduction one (entry M s) (entry M t) (entry K s) (entry K t) n

def zeroData (M K R n : PTm k) := pairT (pairT M K) (pairT R n)

ipra_subst zeroCharge [subst_entry,subst_deduction]
ipra_subst zeroData

def zeroBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  zeroCharge (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

/-- Unscaled cost `Z` along the route `R`. -/
def zeroSum (M K R n Q : PTm k) := ap2 (sumF zeroBody) Q (zeroData M K R n)

ipra_subst zeroSum [subst_zeroData]

theorem zero_at (M K R n s : PTm k) :
    Γ ⊢[PRAAx] inst2 zeroBody s (zeroData M K R n) ≐ zeroCharge M K R n s := by
  ipra_eval [zeroBody,zeroData,subst_zeroCharge]

def zeroRow (M K R n labels q places x N b m B H s : PTm k) : Fm PTm k :=
  let t := entry R s
  let τ := entry labels s
  let σ := entry labels t
  dvd q (τ+σ) ⋏
    siteCaps (entry M s) (entry K s) n τ q places x N b m B H ⋏
    siteCaps (entry M t) (entry K t) n σ q places x N b m B H

ipra_subst zeroRow {v} [subst_entry,subst_siteCaps,dvd,rem]

def zeroRows (M K R n Q labels q places x N b m B H : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift Q) ⟶
    zeroRow (Syn.shift M) (Syn.shift K) (Syn.shift R) (Syn.shift n) (Syn.shift labels)
      (Syn.shift q) (Syn.shift places) (Syn.shift x) (Syn.shift N) (Syn.shift b)
      (Syn.shift m) (Syn.shift B) (Syn.shift H) (var 0))

ipra_subst zeroRows {v} [Syn.subst_shift,Syn.shift_subst,subst_zeroRow]

theorem zero_sum_le {M K R n Q labels q places x N b m B H : PTm k}
    (small : Γ ⊢[PRAAx] le (offWeight x N b) b)
    (hq : Γ ⊢[PRAAx] le (num 3) q) (rows : Γ ⊢[PRAAx] minusList q places)
    (caps : Γ ⊢[PRAAx] zeroRows M K R n Q labels q places x N b m B H) :
    Γ ⊢[PRAAx] le (zeroSum M K R n Q) (Q*zeroAllowance x N b m B H) := by
  unfold zeroSum
  apply sum_le_uniform_bound zeroBody
  ipra_enter [hs] with [small,hq,rows] using [subst_minusList,subst_offWeight,subst_zeroData,subst_zeroAllowance]
  have edge := caps.allOpen.wk.impE hs
  exact le_congr (zero_at _ _ _ _ _).eqSymm (.eqRefl _)
    (zero_deduction small hq rows edge.andE₁ edge.andE₂.andE₁ edge.andE₂.andE₂)

/-- Recover exactly the entry of the directed matrix used after Fubini. -/
theorem zero_column (p J M K A B E n r a Q : PTm k) (he : Γ ⊢[PRAAx] entry E a ≐ zero) :
    Γ ⊢[PRAAx] inst2 (pB directedMatrix) a (pairT Q (siteData p J M K A B E n r)) ≐
      pw p J * zeroSum M K (entry A a) n Q := by
  refine (pB_at directedMatrix a Q (siteData p J M K A B E n r)).eqTrans
    (sum_scale_bounded _ zeroBody Q (pw p J) (zeroData M K (entry A a) n) _ ?_)
  ipra_enter [_hs] with [he] using [subst_siteData,subst_zeroData,subst_entry,pw]
  ipra_rw [directed_matrix_at,zero_at]
  dsimp only [directedCost,zeroCharge]
  ipra_rw [he,pw_zero,monus_zero] using [subst_deduction,pw,subst_entry]

theorem zero_column_le {p J M K A B E n r a Q labels q places x N b m C H : PTm k}
    (he : Γ ⊢[PRAAx] entry E a ≐ zero)
    (hx : Γ ⊢[PRAAx] le one x) (hn : Γ ⊢[PRAAx] le x N)
    (hq : Γ ⊢[PRAAx] le (num 3) q) (rows : Γ ⊢[PRAAx] minusList q places)
    (caps : Γ ⊢[PRAAx] zeroRows M K (entry A a) n Q labels q places x N b m C H) :
    let Z := zeroSum M K (entry A a) n Q
    Γ ⊢[PRAAx] inst2 (pB directedMatrix) a (pairT Q (siteData p J M K A B E n r)) ≐ pw p J*Z ⋏
      le Z (Q*(two*(b+C)+m*offWeight x N b+H)) := by
  intro Z
  have small := off_le b hx hn
  exact .andI (zero_column _ _ _ _ _ _ _ _ _ _ _ he)
    (le_trans (zero_sum_le small hq rows caps) (mul_le_mul_left Q (allowance_le _ _ _ _ _ _ small)))

#print axioms zero_sum_le
#print axioms zero_column
#print axioms zero_column_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
