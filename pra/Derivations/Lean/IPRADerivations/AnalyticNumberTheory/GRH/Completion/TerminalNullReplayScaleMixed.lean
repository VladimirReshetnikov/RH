import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedCoupling

/-! Reduce the grade of a lifted coupling to its pure directions. Mixed multinomials supply the needed prime factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pure_contraction (p F S H e A X Y N i j m l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (degree : Γ ⊢[PRAAx] totalDegree A N ≐ pw p e)
    (h : Γ ⊢[PRAAx] pureAt A N (pw p e) i) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (couplingCoefficient p F S H A X Y N j m) l ≐
      entry (liftPairing p F S H e X Y i j m) l := by
  unfold couplingCoefficient liftWeighted
  ipra_rw [contraction_pure p F S H e X Y A N i j m hp degree h] using [subst_entry,subst_scalarVector]
  exact unit_scalar_coordinate _ _ _ _ _ (pure_multinomial_one _ _ _ _ h degree) hl
    (lifted_pair_bound _ _ _ _ _ _ _ _ _ _ _ hp hl)

def pureGrades (p F S H e A X Y N j m l V D I g : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    pureAt (Syn.shift A) (Syn.shift N) (pw (Syn.shift p) (Syn.shift e)) (var 0) ⟶
    gradedEquations (Syn.shift p) (Syn.shift V) (Syn.shift D) (Syn.shift I) (Syn.shift g)
      (entry (liftPairing (Syn.shift p) (Syn.shift F) (Syn.shift S) (Syn.shift H) (Syn.shift e)
        (Syn.shift X) (Syn.shift Y) (var 0) (Syn.shift j) (Syn.shift m)) (Syn.shift l)))
ipra_subst pureGrades [Syn.subst_shift,Syn.shift_subst,subst_pureAt,subst_gradedEquations,
  subst_entry,subst_liftPairing]

theorem scale_coupling (p F S H e A X Y N j m l V D I g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le I D) (hl : Γ ⊢[PRAAx] lt l F)
    (degree : Γ ⊢[PRAAx] totalDegree A N ≐ pw p e)
    (h : Γ ⊢[PRAAx] pureGrades p F S H e A X Y N j m l V D I g) :
    Γ ⊢[PRAAx] gradedEquations p V D I g (entry (couplingCoefficient p F S H A X Y N j m) l) := by
  ipra_cases (multinomial_dichotomy _ _ _ _ hp degree) as [div,pure] with [hp,hI,hl,degree,h]
  · exact graded_at _ _ _ _ _ _ _ _ hp hI (.orI₁ (scalar_multiple _ _ _ _ _ hp (.orI₁ div))) hl
  · ipra_rw [pure_contraction p F S H e A X Y N _ j m l hp degree pure.andE₁ hl]
      using [subst_gradedEquations]
    ipra_elim h at (lastPositive A N) with [pure.andE₁.andE₁,pure.andE₁] using
      [pureGrades,subst_pureAt,subst_gradedEquations,subst_entry,subst_liftPairing]

#print axioms pure_contraction
#print axioms scale_coupling

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
