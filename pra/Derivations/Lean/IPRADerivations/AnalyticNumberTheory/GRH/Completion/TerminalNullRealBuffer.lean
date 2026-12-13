import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRealMinor

/-! A bounded test for all coefficients of a polynomial buffer at once.
The two sides of a single pair equality encode both the integral
denominator and the zero imaginary coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalHorner (qzero canonical canonical_congr)
open GaussianRationalSyntheticDivision (qone qzero_canonical qone_canonical)
open GaussianRationalFiniteSum (sum_canonical subst_sum)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient exponent_inside exponent_outside)
open GaussianRationalL1 (rawDen subst_rawDen)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalArgmin (left subst_left)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (allB all_intro all_elim eqb_cases eq_of_eqb one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def lhs (q : PTm n) := pairT (rawDen q) (left (sndT q) scalarZero)
private def rhs (q : PTm n) := pairT one (left scalarZero (sndT q))
ipra_subst lhs
ipra_subst rhs

private def testBody : PTm 2 :=
  let q := entry (var 1) (var 0)
  eqb (lhs q) (rhs q)

private theorem test_at (P i : PTm n) :
    inst2 testBody i P = eqb (lhs (entry P i)) (rhs (entry P i)) := by
  simp only [testBody,inst2,subst_eqb,subst_lhs,subst_rhs,subst_entry,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

def realBuffer (P N : PTm n) := allB testBody (succ N) P ≐ one
ipra_subst realBuffer

theorem realBuffer_at (P N i : PTm n) (h : Γ ⊢[PRAAx] realBuffer P N)
    (hi : Γ ⊢[PRAAx] le i N) : Γ ⊢[PRAAx] realInteger (entry P i) := by
  have pass := all_elim testBody h (Common.succ_le_succ hi)
  rw [test_at] at pass
  ipra_cases (eqb_cases (lhs (entry P i)) (rhs (entry P i))) as [no,yes] with [pass]
  · exact .botE _ (pass.impE no)
  have eq := eq_of_eqb yes
  exact .andI ((fst_pair _ _).eqSymm.eqTrans ((congrFst eq).eqTrans (fst_pair _ _)))
    ((snd_pair _ _).eqSymm.eqTrans ((congrSnd eq).eqTrans (snd_pair _ _)))

theorem realBuffer_intro (P N : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift N) ⟶ realInteger (entry (Syn.shift P) (var 0)))) :
    Γ ⊢[PRAAx] realBuffer P N := by
  apply all_intro testBody
  ipra_enter [hi]
  have row := h.allOpen.wk.impE ((succ_monus_succ _ _).eqSymm.eqTrans hi)
  rw [test_at]
  have pass := eqb_of_eq (congrPairT row.andE₁ row.andE₂)
  exact .impI (one_ne_zero _ (pass.wk.eqSymm.eqTrans Prf.hyp0))

#print axioms realBuffer_at
#print axioms realBuffer_intro

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
