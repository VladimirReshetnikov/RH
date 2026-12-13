import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullOuterDegrees

/-! Sparse multiplication over heights. A zero degree contributes
the empty product and a pure degree vector selects one factor. The
same proof applies to natural weights and monic algebra vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 1730000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open TerminalFillingKronecker (totalDegree)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open private before_empty from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialSelect

variable (f : PTm 2) (op : PTm 3)

def outerStep (D x i z : PTm n) :=
  sel (eqb (entry D i) zero) z
    (sel (eqb (totalDegree D i) zero) (inst2 f i x) (inst3 op z (inst2 f i x) x))
ipra_subst outerStep [sel,totalDegree]

private def outerBase : PTm 1 := fstT (var 0)
private def outerNext : PTm 3 :=
  outerStep f op (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0) (var 1)

def heightFold (D b x N : PTm n) :=
  ap2 (rec2 outerBase (outerNext f op)) N (pairT b (pairT D x))
ipra_subst heightFold

theorem height_fold_zero (D b x : PTm n) :
    Γ ⊢[PRAAx] heightFold f op D b x zero ≐ b :=
  by
    refine (rec2_zero outerBase (outerNext f op) (pairT b (pairT D x))).eqTrans ?_
    ipra_eval [outerBase]

theorem height_fold_step (D b x i : PTm n) :
    Γ ⊢[PRAAx] heightFold f op D b x (succ i) ≐ outerStep f op D x i (heightFold f op D b x i) := by
  refine (rec2_succ outerBase (outerNext f op) i (pairT b (pairT D x))).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 (outerNext f op) i (heightFold f op D b x i) (pairT b (pairT D x)) ≐ _
  ipra_eval [outerNext,subst_outerStep]

private theorem pure_fold_step (D b x N t i j : PTm n)
    (h : Γ ⊢[PRAAx] pureAt D N t i)
    (z : Γ ⊢[PRAAx] totalDegree D i ≐ zero) (nz : Γ ⊢[PRAAx] neg (entry D i ≐ zero))
    (hj : Γ ⊢[PRAAx] lt j N)
    (ih : Γ ⊢[PRAAx] lt i j ⟶ heightFold f op D b x j ≐ inst2 f i x)
    (bound : Γ ⊢[PRAAx] lt i (succ j)) :
    Γ ⊢[PRAAx] heightFold f op D b x (succ j) ≐ inst2 f i x := by
  ipra_cases (lt_or_eq_of_le (Order.le_of_lt_succ bound)) as [lt,eq] with [h,z,nz,hj,ih]
  · have ne := show _ ⊢[PRAAx] neg (j ≐ i) from
      Prf.impI (lt_irrefl i _ (lt_congr (.eqRefl _) Prf.hyp0 lt.wk))
    exact (height_fold_step _ _ _ _ _ _).eqTrans
      ((sel_one (eqb_of_eq (pure_other _ _ _ _ _ h hj ne))).eqTrans (ih.impE lt))
  · ipra_rw [eq.eqSymm] using [subst_heightFold]
    exact (height_fold_step _ _ _ _ _ _).eqTrans
      ((sel_zero (eqb_of_ne nz)).eqTrans (sel_one (eqb_of_eq z)))

theorem height_fold_pure (p e D b x N i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (degree : Γ ⊢[PRAAx] totalDegree D N ≐ pw p e)
    (h : Γ ⊢[PRAAx] pureAt D N (pw p e) i) :
    Γ ⊢[PRAAx] heightFold f op D b x N ≐ inst2 f i x := by
  have z := before_empty _ _ _ h.andE₁ (h.andE₂.andE₁.eqTrans degree.eqSymm)
  have pos := h.andE₂.andE₁.eqTrans (Valuation.pw_pos' (ValuationMul.p_pos hp.andE₁) e)
  have nz : Γ ⊢[PRAAx] neg (entry D i ≐ zero) :=
    .impI (succ_ne_zero (a := pred (pw p e)) (pos.wk.eqSymm.eqTrans Prf.hyp0))
  refine Prf.impE (φ := lt i N) ?_ h.andE₁
  ipra_induct_upto N (by exact ⟨lt_QF _ _,trivial⟩) using [subst_heightFold,subst_inst2]
  · exact .impI (lt_irrefl zero _ (lt_of_le_of_lt (zero_le _) Prf.hyp0))
  · ipra_step [ih,hj] with [h,z,nz] using [subst_heightFold,subst_inst2,
      subst_pureAt,subst_entry,totalDegree]
    exact .impI (pure_fold_step f op _ _ _ _ _ _ _ h.wk z.wk nz.wk hj.wk ih.wk Prf.hyp0)

#print axioms height_fold_zero
#print axioms height_fold_step
#print axioms height_fold_pure

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
