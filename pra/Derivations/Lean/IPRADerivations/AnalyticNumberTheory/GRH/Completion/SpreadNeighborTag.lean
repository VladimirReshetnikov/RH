import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPivot
import IPRADerivations.Foundations.GuardedTotalization

/-! The local reverse label is a total term on arbitrary natural
rows. One scan finds a unit modulo p. If this fails a second scan
on the quotients detects the order-p case. A double failure gives
the zero tag. All three ranges fit the single-place allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTag

open_ipra
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open SpreadNeighborDigits (low low_lt)
open SpreadNeighborProfile (simple lifted simple_lt lifted_lt subst_simple subst_lifted)
open SpreadNeighborNormalize (norm data subst_data field square)
open SpreadNeighborPivot (scan index subst_scan subst_index found)
open SpreadMassNeighbors (localCount lines)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def divide (v : PTm 2) : PTm 2 := quo (inst2 v (var 0) (sndT (var 1))) (fstT (var 1))

def choose (v : PTm 2) (p i x yes no : PTm n) :=
  sel (eqb (monus (succ i) (scan v p i x)) zero) no yes

def light (v : PTm 2) (p i x : PTm n) :=
  simple (norm v) p (index v p i x) (data v p (index v p i x) x)

def heavy (v : PTm 2) (p i x : PTm n) :=
  lifted (norm v) p i (index v p i x) (data v (p*p) (index v p i x) x)

def reduced (v : PTm 2) (p i x : PTm n) := choose v p i x (light v p i x) zero

def tag (v : PTm 2) (p i x : PTm n) :=
  choose v p i x (heavy v p i x) (reduced (divide v) p i (pairT p x))

ipra_subst choose [sel,subst_scan]
ipra_subst light [subst_simple,subst_index,subst_data]
ipra_subst heavy [subst_lifted,subst_index,subst_data]
ipra_subst reduced [subst_choose,subst_light]
ipra_subst tag [subst_choose,subst_heavy,subst_reduced]

theorem divide_at (v : PTm 2) (p t x : PTm n) :
    Γ ⊢[PRAAx] inst2 (divide v) t (pairT p x) ≐ quo (inst2 v t x) p := by
  ipra_eval [divide]
  exact congrAp2 quoF (congrInst2 v (.eqRefl _) (snd_pair _ _)) (.eqRefl _)

theorem yes {v : PTm 2} {p i x : PTm n} (a b : PTm n)
    (h : Γ ⊢[PRAAx] lt (scan v p i x) (succ i)) : Γ ⊢[PRAAx] choose v p i x a b ≐ a :=
  sel_zero (eqb_of_ne (.impI (le_lt_absurd _ Prf.hyp0 h.wk)))

theorem no {v : PTm 2} {p i x : PTm n} (a b : PTm n)
    (h : Γ ⊢[PRAAx] le (succ i) (scan v p i x)) : Γ ⊢[PRAAx] choose v p i x a b ≐ b :=
  sel_one (eqb_of_eq h)

theorem reduced_le (v : PTm 2) (p i x : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le (reduced v p i x) (lines p i) := by
  unfold reduced
  ipra_rcases lt_or_le (scan v p i x) (succ i) as hit | miss with [hp]
  · ipra_rw [yes _ _ hit]
    exact SpreadNeighborLines.fits _ _ _ _ hp (found v _ _ _ hit).andE₁
      (low_lt _ _ _ _ hp)
  · ipra_rw [no _ _ miss]
    exact zero_le _

theorem heavy_gt (v : PTm 2) (p i x : PTm n) :
    Γ ⊢[PRAAx] lt (lines p i) (heavy v p i x) := by
  unfold heavy lifted SpreadNeighborLabels.primitive
  ipra_le!

theorem below (v : PTm 2) (p i x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] lt (tag v p i x) (localCount p i) := by
  unfold tag
  ipra_rcases lt_or_le (scan v p i x) (succ i) as hit | miss with [hp]
  · ipra_rw [yes _ _ hit]
    exact lifted_lt _ _ _ _ _ hp.andE₁ (square _ _ _ _ _ hp (found _ _ _ _ hit))
  · ipra_rw [no _ _ miss]
    unfold localCount
    ipra_le sl (reduced_le (divide v) p i (pairT p x) hp.andE₁) + 𝔞 (pw p i)*𝔞 (lines p i)

#print axioms below

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTag
