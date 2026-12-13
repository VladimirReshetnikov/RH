import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityCell
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalPartialReindex

/-! A finite reindexing criterion from a left inverse on nonzero entries and a value-preserving right inverse everywhere. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityInject

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero)
open GaussianRationalFiniteSum (sum)
open GaussianTranslatedNonconstant (recode recode_congr)
open GaussianRationalPartialReindex (crossed rowSupport columnSupport partial_reindex_sum)
open private inverseFrom from IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalPartialReindex

variable {n : ℕ} {Γ : List (Fm PTm n)}

def forward (f p q : PTm 2) (N i x : PTm n) : Fm PTm n :=
  ((inst2 p i x ≐ N) ⋏ (inst2 f i x ≐ qzero)) ⋎
    (lt (inst2 p i x) N ⋏ (inst2 q (inst2 p i x) x ≐ i))

def backward (f g p q : PTm 2) (M j x : PTm n) : Fm PTm n :=
  lt (inst2 q j x) M ⋏ (inst2 p (inst2 q j x) x ≐ j) ⋏ (inst2 f (inst2 q j x) x ≐ inst2 g j x)

def laws (f g p q : PTm 2) (M N x : PTm n) :=
  (.all (lt (var 0) (Syn.shift M) ⟶ forward f p q (Syn.shift N) (var 0) (Syn.shift x))) ⋏
  (.all (lt (var 0) (Syn.shift N) ⟶ backward f g p q (Syn.shift M) (var 0) (Syn.shift x)))

ipra_subst forward
ipra_subst backward
ipra_subst laws [Syn.subst_shift,Syn.shift_subst]

private theorem at_left (f g p q : PTm 2) (M N x i : PTm n) (h : Γ ⊢[PRAAx] laws f g p q M N x)
    (hi : Γ ⊢[PRAAx] lt i M) : Γ ⊢[PRAAx] forward f p q N i x := by
  have l := h.andE₁
  ipra_elim l at i with [hi] using [subst_forward]

private theorem at_right (f g p q : PTm 2) (M N x j : PTm n) (h : Γ ⊢[PRAAx] laws f g p q M N x)
    (hj : Γ ⊢[PRAAx] lt j N) : Γ ⊢[PRAAx] backward f g p q M j x := by
  have r := h.andE₂
  ipra_elim r at j with [hj] using [subst_backward]

private theorem congr_input (p : PTm 2) (x : PTm n) {i j : PTm n}
    (e : Γ ⊢[PRAAx] i ≐ j) : Γ ⊢[PRAAx] inst2 p i x ≐ inst2 p j x :=
  (toPR_eq p ![i,x]).eqSymm.eqTrans
    ((congrAp2 (PTm.toPR p) e (.eqRefl x)).eqTrans (toPR_eq p ![j,x]))

private theorem pair_law (f g p q : PTm 2) (M N x i j : PTm n)
    (h : Γ ⊢[PRAAx] laws f g p q M N x) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] Fm.iff (inst2 p i x ≐ j) (inst2 q j x ≐ i) := by
  have l := at_left _ _ _ _ _ _ _ _ h hi
  have r := at_right _ _ _ _ _ _ _ _ h hj
  refine .andI (.orE l ?_ ?_) (.impI ((congr_input p x Prf.hyp0.eqSymm).eqTrans r.andE₂.andE₁.wk))
  · ipra_branch miss with [hj]
    exact .impI (lt_irrefl j _ (lt_congr (.eqRefl _) (miss.andE₁.wk.eqSymm.eqTrans Prf.hyp0) hj.wk))
  · ipra_branch hit
    exact .impI ((congr_input q x Prf.hyp0.eqSymm).eqTrans hit.andE₂.wk)

private theorem zero_code : Γ ⊢[PRAAx] recode (qzero : PTm n) ≐ qzero := by
  unfold recode
  ipra_gauss_eq

theorem reindex (f g p q : PTm 2) (M N x : PTm n) (h : Γ ⊢[PRAAx] laws f g p q M N x) :
    Γ ⊢[PRAAx] sum f M x ≐ sum g N x := by
  apply partial_reindex_sum f g p q M N x
  · unfold crossed inverseFrom
    ipra_enter [hi,hj] with [h] using [subst_laws]
    exact pair_law _ _ _ _ _ _ _ _ _ h hi hj
  · unfold rowSupport
    ipra_enter [hi,miss] with [h] using [subst_laws]
    have l := at_left _ _ _ _ _ _ _ _ h hi
    refine .orE l ((recode_congr Prf.hyp0.andE₂).eqTrans zero_code) ?_
    ipra_branch hit with [miss]
    exact lt_irrefl _ _ (le_trans hit.andE₁ miss)
  · unfold columnSupport
    ipra_enter [hj] with [h] using [subst_laws]
    have r := at_right _ _ _ _ _ _ _ _ h hj
    exact .andI (.impI (recode_congr r.andE₂.andE₂.wk))
      (.impI (lt_irrefl _ _ (le_trans r.andE₁.wk Prf.hyp0)))

#print axioms reindex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityInject
