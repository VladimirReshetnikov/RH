import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityError

/-! A single linear choice of both cutoffs absorbs the cardinality loss and leaves an arbitrary dyadic precision. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open TerminalVacuumJacobiSigmaParityRadius (radius margin width)
open TerminalVacuumJacobiSigmaParityDirections (errorCap)
open TerminalVacuumJacobiSigmaParityRadial (pairCap cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)
def cutoff (T : PTm n) := two*T
def extent (T : PTm n) := num 8*T
ipra_subst cutoff
ipra_subst extent

theorem dimensions (N T : PTm n) (b s : ZT n) (h : Γ ⊢[PRAAx] lt (margin N b s) T) :
    Γ ⊢[PRAAx] le (radius N T b s) (cutoff T) ⋏ le (width N (cutoff T) b s) (extent T) := by
  have ht := le_trans (zero_le _) (le_of_lt h)
  unfold radius width cutoff extent
  exact .andI (by ipra_le sl h) (by ipra_le 2*sl h+𝔞(margin N b s)+2*sl ht)

theorem self_bound (k : PTm n) : Γ ⊢[PRAAx] le k (unit k) := by
  ipra_induct k (le_QF _ _) using [subst_unit]
  · exact zero_le _
  · ipra_step [ih]
    ipra_scope i sh Δ
    have p := unit_positive (Γ := Δ) i
    refine le_congr (.eqRefl _) (pw_succ two i).eqSymm ?_
    change Δ ⊢[PRAAx] le (succ i) (unit i*two)
    ipra_le sl ih+sl p

private theorem mult {a b x y : PTm n} (h : Γ ⊢[PRAAx] le a (unit x)) (k : Γ ⊢[PRAAx] le b (unit y)) :
    Γ ⊢[PRAAx] le (a*b) (unit (x+y)) :=
  le_congr (.eqRefl _) (pw_add two x y).eqSymm (Common.mul_le_mul h k)

theorem constant_bound : Γ ⊢[PRAAx] le (errorCap : PTm n) (unit (num 38)) := by
  have small : Γ ⊢[PRAAx] le (num 3) (unit two) :=
    le_congr (.eqRefl _) (pw_numeral 2 2).eqSymm (le_succ_self (num 3))
  have high := le_congr (.eqRefl _) (pw_pow two two (num 8)) (pw_le_pw (num 8) small)
  have hcap : Γ ⊢[PRAAx] le cap (unit (two+two*num 8)) := mult small high
  have p := mult hcap hcap
  have f : Γ ⊢[PRAAx] le (num 4) (unit two) :=
    le_congr (.eqRefl _) (pw_numeral 2 2).eqSymm (le_refl _)
  exact le_congr (show Γ ⊢[PRAAx] num 4*pairCap ≐ errorCap by unfold errorCap; ipra_ring)
    (congrAp2 powF (by ipra_ring) (.eqRefl _)) (mult f p)

theorem budget (T m : PTm n) (hT : Γ ⊢[PRAAx] le (num 20) T) (hm : Γ ⊢[PRAAx] le m T) :
    Γ ⊢[PRAAx] le ((extent T*(extent T*errorCap))*unit m) (one*unit (T*T)) := by
  have step := self_bound (Γ := Γ) (extent T)
  have total := mult (mult step (mult step constant_bound)) (le_refl (unit m))
  have time : Γ ⊢[PRAAx] le (extent T+(extent T+num 38)+m) (T*T) := by
    unfold extent
    ipra_le (𝔞 T+3)*sl hT+sl hm+22
  exact le_congr (.eqRefl _) (one_mul _).eqSymm (le_trans total (unit_monotone time))

#print axioms dimensions
#print axioms self_bound
#print axioms constant_bound
#print axioms budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityBudget
