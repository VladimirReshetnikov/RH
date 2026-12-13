import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotMatrix

/-! Apply an arbitrary sparse linear substitution to a vector. Each
slot reads exactly the listed source coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum subst_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def linearData (M x i : PTm n) := pairT M (pairT x i)
ipra_subst linearData

def linearTerm : PTm 2 :=
  let u := sndT (var 1)
  let z := cell (fstT (var 1)) (sndT u) (var 0)
  qmul (sndT z) (entry (fstT u) (fstT z))

def linearForm (M x m i : PTm n) := sum linearTerm m (linearData M x i)
ipra_subst linearForm [subst_sum]

theorem linear_term_at (M x i a : PTm n) :
    Γ ⊢[PRAAx] inst2 linearTerm a (linearData M x i) ≐
      qmul (sndT (cell M i a)) (entry x (fstT (cell M i a))) := by
  ipra_eval [linearTerm,linearData,subst_qmul,subst_entry,subst_cell]

theorem linear_term_read (x Y G C m Q N i a : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q N)) (ha : Γ ⊢[PRAAx] lt a m) :
    Γ ⊢[PRAAx] inst2 linearTerm a (linearData (linearMatrix Y G C m Q N) x i) ≐
      qmul (linearWeight Y G C m N i a) (entry x (linearIndex N m i a)) := by
  have eq := linear_matrix_at Y G C m Q N i a hi ha
  exact (linear_term_at _ _ _ _).eqTrans (qmul_congr eq.sndE (entry_congr (.eqRefl _) eq.fstE))

#print axioms linear_term_at
#print axioms linear_term_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
