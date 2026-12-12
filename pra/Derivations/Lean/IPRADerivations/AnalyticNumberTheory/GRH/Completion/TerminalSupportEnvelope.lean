import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSupportMass

/-! Aggregate arbitrary Euclidean majorants with a common rational
denominator. Rounding each observed coefficient costs at most
one dyadic unit per path. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSupportEnvelope

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded)
open TerminalGeneratorProjection (target)
open TerminalSupportMass (subst_count count countBody data count_at)
open TerminalSupportRadius (radius rounded)
open TerminalThetaPolynomial (support)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def heights (a : PTm 2) (X y : PTm n) := ap2 (sumF a) X y

def envelope (a : PTm 2) (U m i X y B : PTm n) := Fm.all (lt (var 0) (Syn.shift X) ⟶
  bounded (target (cell (support (Syn.shift U)) (var 0) zero) (Syn.shift m) (Syn.shift i))
    (inst2 a (var 0) (Syn.shift y)) (Syn.shift B))

ipra_subst heights
ipra_subst envelope [Syn.subst_shift,Syn.shift_subst]

theorem count_succ (U m i X k : PTm n) :
    Γ ⊢[PRAAx] count U m i (succ X) k ≐
      count U m i X k+radius (target (cell (support U) X zero) m i) k :=
  (sum_succ' countBody X (data U m i k)).eqTrans (congrAdd (.eqRefl _) (count_at _ _ _ _ _))

theorem aggregate (a : PTm 2) (U m i X y B k : PTm n)
    (hb : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] envelope a U m i X y B) :
    Γ ⊢[PRAAx] le (count U m i X k*B) (heights a X y*unit k+X*B) := by
  ipra_induct_upto X (le_QF _ _) using [subst_count,subst_heights]
  · exact le_congr ((congrMul (sum_zero countBody _) (.eqRefl B)).eqTrans (zero_mul B)).eqSymm
      (.eqRefl _) (zero_le _)
  · ipra_step [ih,hj] with [hb,h] using [subst_count,subst_heights]
    ipra_scope j sh Δ shifting [U,m,i,y,B,k]
    ipra_specialize h at j as v with [hj] using [envelope]
    have low := rounded _ k' _ B' hb v
    have l := congrMul (count_succ (Γ := Δ) U' m' i' j k') (.eqRefl B')
    have r := congrAdd (congrMul (sum_succ' (Γ := Δ) a j y') (.eqRefl (unit k'))) (.eqRefl (succ j*B'))
    change Δ ⊢[PRAAx] le (count U' m' i' j k'*B') (ap2 (sumF a) j y'*unit k'+j*B') at ih
    change Δ ⊢[PRAAx] le (radius (target (cell (support U') j zero) m' i') k'*B') (inst2 a j y'*unit k'+B') at low
    exact le_congr l.eqSymm r.eqSymm (le_congr (by ipra_ring) (by ipra_ring)
      (add_le_add₂ ih low))

#print axioms aggregate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSupportEnvelope
