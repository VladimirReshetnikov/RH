import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairLiteral

/-! One finite list of new addresses redirects each scalar to a
candidate for its conjugate at the chosen embedding. The same
list serves every response, support and group entry. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_congr subst_point point_mul)
open GaussianRationalConjugationFiniteOperations (pointBody point_sum point_body_at)
open GaussianScalarColumnSelection (cell_congr)
open TerminalGeneratorProjection (approx subst_approx subst_target error transport multiply accumulate)
open TerminalThetaPolynomial (response support group)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def redirect (W D : PTm n) := pairT (fstT W) D

def mirror (W D U N G X : PTm n) := selected (redirect W D) U N G X

def pairedSample (W D m i E B R j : PTm n) :=
  approx (point (TerminalGeneratorProjection.target (get W (get (redirect W D) j)) m i)) (TerminalGeneratorProjection.target (get W j) m i) E B R

def pairedPool (W D m i E B R : PTm n) :=
  Fm.all (lt (var 0) (succ (fstT (Syn.shift W))) ⟶ pairedSample (Syn.shift W) (Syn.shift D)
    (Syn.shift m) (Syn.shift i) (Syn.shift E) (Syn.shift B) (Syn.shift R) (var 0))

ipra_subst redirect
ipra_subst mirror [subst_selected,subst_redirect]
ipra_subst pairedSample [subst_approx,subst_point,subst_target,subst_get,subst_redirect]
ipra_subst pairedPool [Syn.subst_shift,Syn.shift_subst,subst_pairedSample]

theorem get_congr (W : PTm n) {i j : PTm n} (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] get W i ≐ get W j := by
  ipra_rw [h] using [subst_get]

theorem target_congr (m i : PTm n) {U V : PTm n} (h : Γ ⊢[PRAAx] U ≐ V) :
    Γ ⊢[PRAAx] TerminalGeneratorProjection.target U m i ≐ TerminalGeneratorProjection.target V m i := by
  ipra_rw [h] using [subst_target]

variable (W D m i E B R : PTm n)

theorem paired_sample (j : PTm n) (p : Γ ⊢[PRAAx] pairedPool W D m i E B R) :
    Γ ⊢[PRAAx] pairedSample W D m i E B R j := by
  let N := succ (fstT W)
  have hj := (div_mod_at (Γ := Γ) (x := j) (.eqRefl N)).andE₂
  have a : Γ ⊢[PRAAx] pairedSample W D m i E B R (rem j N) := by
    ipra_elim p at (rem j N) with [hj] using [pairedPool,subst_pairedSample]
  have b : Γ ⊢[PRAAx] get W j ≐ get W (rem j N) :=
    entry_congr (.eqRefl _) (Division.rem_idempotent (x := j) (.eqRefl N)).eqSymm
  have c : Γ ⊢[PRAAx] get (redirect W D) j ≐ get (redirect W D) (rem j N) := by
    unfold get redirect
    ipra_rw [fst_pair (fstT W) D]
    exact entry_congr (.eqRefl _) (Division.rem_idempotent (x := j) (.eqRefl N)).eqSymm
  exact transport (point_congr (target_congr _ _ (get_congr W c))) (target_congr _ _ b) a

theorem paired_factor (j z z' : PTm n) (p : Γ ⊢[PRAAx] pairedPool W D m i E B R)
    (h : Γ ⊢[PRAAx] z ≐ get W j) (h' : Γ ⊢[PRAAx] z' ≐ get W (get (redirect W D) j)) :
    Γ ⊢[PRAAx] approx (point (TerminalGeneratorProjection.target z' m i)) (TerminalGeneratorProjection.target z m i) E B R :=
  transport (point_congr (target_congr _ _ h')) (target_congr _ _ h) (paired_sample W D m i E B R j p)

#print axioms get_congr
#print axioms target_congr
#print axioms paired_sample
#print axioms paired_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
