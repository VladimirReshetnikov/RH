import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonTrace
import IPRADerivations.Core.EvalTactics

/-! From a current vertex j of a monic polynomial, choose the
smallest rational slope to a nonzero coefficient on its right.
Ineligible indices are sent to the leading term. The final index
is a fixed point of the selector. -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonSelect

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.Signum (sg)
open RationalArgmin (rationalLE rationalLE_congr selected selected_spec selected_minimal subst_selected)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open Totatives (sg_le sg_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def code (P j i : PTm n) := sg (monus i j)*sg (zabs (numeratorOf (entry P i)))

def candidate (P m j i : PTm n) :=
  let b := code P j i
  b*i+monus one b*m

def secant (P p j k : PTm n) :=
  normalize (value p (entry P k)-value p (entry P j)) (monus k j)

def key (P p m j i : PTm n) :=
  secant P p j (candidate P m j i)

def data (P p m j : PTm n) := pairT (pairT P p) (pairT m j)
def body : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  key (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

def advance (P p m j : PTm n) :=
  candidate P m j (selected (PTm.toPR body) m (data P p m j))

ipra_subst code [sg,subst_zabs,subst_numeratorOf,subst_entry]
ipra_subst candidate [subst_code]
ipra_subst secant [subst_normalize,subst_value,subst_entry]
ipra_subst key [subst_secant,subst_candidate]
ipra_subst data
ipra_subst advance [subst_candidate,subst_selected,subst_data]

theorem read (P p m j i : PTm n) :
    Γ ⊢[PRAAx] RationalArgmin.value (PTm.toPR body) i (data P p m j) ≐ key P p m j i := by
  refine (toPR_eq (Γ := Γ) body ![i,data P p m j]).eqTrans ?_
  change Γ ⊢[PRAAx] inst2 body i (data P p m j) ≐ _
  ipra_eval [body,data]

theorem eligible (P m j i : PTm n) (hj : Γ ⊢[PRAAx] lt j i)
    (hi : Γ ⊢[PRAAx] nonzero (entry P i)) :
    Γ ⊢[PRAAx] candidate P m j i ≐ i := by
  have b : Γ ⊢[PRAAx] code P j i ≐ one :=
    (congrMul (sg_lt hj) (Common.sg_of_one_le hi)).eqTrans (one_mul _)
  dsimp only [candidate]
  ipra_rw [b]
  exact (congrAdd (one_mul _) (mul_eq_zero_of_left (monus_self _))).eqTrans (add_zero _)

private theorem fallback (P m j i : PTm n) (h : Γ ⊢[PRAAx] code P j i ≐ zero) :
    Γ ⊢[PRAAx] candidate P m j i ≐ m := by
  dsimp only [candidate]
  ipra_rw [h]
  exact (congrAdd (zero_mul _) (congrMul (monus_zero _) (.eqRefl _))).eqTrans
    ((zero_add _).eqTrans (one_mul _))

theorem stopped (P p m j : PTm n) (hj : Γ ⊢[PRAAx] le m j) :
    Γ ⊢[PRAAx] advance P p m j ≐ m :=
  fallback _ _ _ _ (mul_eq_zero_of_left
    (sg_le (le_trans (selected_spec (PTm.toPR body) m (data P p m j)) hj)))

theorem choose (P m j i : PTm n) :
    Γ ⊢[PRAAx] candidate P m j i ≐ m ⋎
      (candidate P m j i ≐ i ⋏ lt j i ⋏ nonzero (entry P i)) := by
  ipra_cases (lt_or_le j i) as [right,other]
  · ipra_cases (lt_or_le zero (zabs (numeratorOf (entry P i)))) as [nz,z] with [right]
    · exact .orI₂ (.andI (eligible _ _ _ _ right nz) (.andI right nz))
    · have hz := le_antisymm z (zero_le _)
      exact .orI₁ (fallback _ _ _ _ (mul_eq_zero_of_right
        ((Common.congrSg hz).eqTrans Signum.sg_zero)))
  · exact .orI₁ (fallback _ _ _ _ (mul_eq_zero_of_left (sg_le other)))

theorem progress (P p m j : PTm n) (hm : Γ ⊢[PRAAx] nonzero (entry P m))
    (hj : Γ ⊢[PRAAx] lt j m) :
    let k := advance P p m j
    Γ ⊢[PRAAx] lt j k ⋏ le k m ⋏ nonzero (entry P k) := by
  intro k
  let i := selected (PTm.toPR body) m (data P p m j)
  have hi : Γ ⊢[PRAAx] le i m := selected_spec _ _ _
  change Γ ⊢[PRAAx] lt j (candidate P m j i) ⋏ le (candidate P m j i) m ⋏ nonzero (entry P (candidate P m j i))
  ipra_cases (choose P m j i) as [top,ok] with [hj,hm,hi]
  · ipra_rw [top] using [subst_nonzero,subst_entry]
    exact .andI hj (.andI (le_refl _) hm)
  · ipra_rcases ok as ⟨eq,h,nz⟩
    ipra_rw [eq] using [subst_nonzero,subst_entry]
    exact .andI h (.andI hi nz)

theorem minimal (P p m j i : PTm n) (hi : Γ ⊢[PRAAx] le i m) (hj : Γ ⊢[PRAAx] lt j i)
    (nz : Γ ⊢[PRAAx] nonzero (entry P i)) :
    Γ ⊢[PRAAx] rationalLE (secant P p j (advance P p m j)) (secant P p j i) := by
  have h := rationalLE_congr (read P p m j _) (read P p m j i)
    (selected_minimal (PTm.toPR body) m i (data P p m j) hi)
  unfold key at h
  ipra_rw [eligible P m j i hj nz] at h using [subst_secant,RationalArgmin.subst_rationalLE]
  exact h

#print axioms progress
#print axioms minimal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonSelect
