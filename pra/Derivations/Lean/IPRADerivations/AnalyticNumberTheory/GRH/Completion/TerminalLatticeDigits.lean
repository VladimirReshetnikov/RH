import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexOrbitPrimes
import IPRADerivations.Foundations.ConstantRadixPacking

/-! Choose m columns from the m square matrices X^j B, j < m.
One base-m² digit specifies the exponent and column at each slot.
The original basis is included even when m = 1. -/

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 6100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed packed_digit packed_lt)
open RationalArithmetic (select select_one select_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def digit (m u i : PTm n) := rem (quo u (pw (m*m) i)) (m*m)
def stage (m u i : PTm n) := quo (digit m u i) m
def slot (m u i : PTm n) := rem (digit m u i) m
def limit (m : PTm n) := pw (m*m) m
def initial (m : PTm n) := packed (var 0) m zero (m*m)

ipra_subst digit
ipra_subst stage
ipra_subst slot
ipra_subst limit
ipra_subst initial

theorem bounded (m u i : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] lt (digit m u i) (m*m) :=
  (div_mod_at (Common.pos_of_one_le (Common.one_le_mul m m hm hm))).andE₂

theorem range (m u i : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] lt (stage m u i) m ⋏ lt (slot m u i) m :=
  .andI (Division.quo_lt_of_lt_mul (Common.pos_of_one_le hm) (bounded m u i hm))
    (div_mod_at (Common.pos_of_one_le hm)).andE₂

private theorem square (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le m (m*m) := by
  ipra_le 𝔞 m*sl hm

theorem zero_stage (m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] stage m (initial m) i ≐ zero ⋏ slot m (initial m) i ≐ i := by
  have hm := le_trans (Common.one_le_succ i) hi
  have h : Γ ⊢[PRAAx] digit m (initial m) i ≐ i := by
    refine packed_digit (var 0) m zero (m*m) i ?_ hi
    ipra_enter [hj] with [hm]
    exact le_trans hj (square _ hm)
  unfold stage slot
  ipra_rw [h]
  exact Division.div_mod_of_lt (Common.pos_of_one_le hm) hi

def body : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  select (eqb (var 0) (fstT b)) (digit (fstT a) (sndT a) (var 0)) (sndT b)

def data (m u i j k : PTm n) := pairT (pairT m u) (pairT i (m*j+k))
def insert (m u i j k : PTm n) := packed body m (data m u i j k) (m*m)

ipra_subst data
ipra_subst insert

theorem body_at (m u i j k l : PTm n) :
    Γ ⊢[PRAAx] inst2 body l (data m u i j k) ≐ select (eqb l i) (digit m u l) (m*j+k) := by
  ipra_eval [body,data]

def admissible (m u i j k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ lt (inst2 body (var 0) (Syn.shift (data m u i j k))) (Syn.shift (m*m)))

private theorem join_lt (m j k : PTm n) (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] lt (m*j+k) (m*m) := by
  ipra_le 𝔞 m*sl hj + sl hk

theorem fits (m u i j k : PTm n) (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] admissible m u i j k := by
  unfold admissible
  ipra_enter [_hl] with [hj,hk] using [subst_data]
  ipra_scope l sh Δ shifting [m,u,i,j,k]
  have h := body_at (Γ := Δ) m' u' i' j' k' l
  ipra_cases (eq_or_ne l i') as [yes,no] with [h,hj,hk]
  · exact lt_congr (h.eqTrans (select_one _ _ _ (eqb_of_eq yes))).eqSymm (.eqRefl _)
      (join_lt _ _ _ hj hk)
  · exact lt_congr (h.eqTrans (select_zero _ _ _ (eqb_of_ne no))).eqSymm (.eqRefl _)
      (bounded m' u' l (le_trans (Common.one_le_succ j') hj))

theorem inside (m u i j k : PTm n) (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] le (insert m u i j k) (limit m) :=
  le_of_lt (packed_lt body m (data m u i j k) (m*m) (fits _ _ _ _ _ hj hk))

theorem at_digit (m u i j k l : PTm n) (hj : Γ ⊢[PRAAx] lt j m)
    (hk : Γ ⊢[PRAAx] lt k m) (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] digit m (insert m u i j k) l ≐ select (eqb l i) (digit m u l) (m*j+k) :=
  (packed_digit body m (data m u i j k) (m*m) l (fits _ _ _ _ _ hj hk) hl).eqTrans
    (body_at m u i j k l)

#print axioms zero_stage
#print axioms inside
#print axioms at_digit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
