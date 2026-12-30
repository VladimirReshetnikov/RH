import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticGaussBox
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.GaussianCyclotomicMatrixMeasurement

/-! # A shell vector from a rectangular change of coordinates

Each input vector includes the primitive evaluations of its selected
polynomial. The change of coordinates and the family of inverse rows
are independent of the choice of polynomial and shell. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticGaussMatrix

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCyclotomicMatrixMeasurement (rows samples measure)
open GaussianEnergyShell (vector threshold)
open GaussianNamedCyclotomicMeasure (budget)
open GaussianNamedFiniteProductFamily (regularRows)
open GaussianNamedLinearForm (nameF)
open GaussianNamedMatrixAction (matrix address inputs)
open GaussianNamedQuadraticPolynomial (coefficients data)
open TerminalVacuumQuadraticGaussBox (scale vector_of_measurements)
open TerminalVacuumCyclotomicPowers (cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bound (h : PR 2) (v w b : PTm 2) (K Y L P d : PTm n) :=
  two*scale P d (budget h v w b K (phi P) L Y)

theorem vector_of_inverse_rows (f g h : PR 2) (t u v w q b : PTm 2)
    (N K x y Y L j P d r A B C D i base : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (cut : Γ ⊢[PRAAx] le (threshold (GaussianOrderedTimeShell.rank base)
      (bound h v w b K Y L P d)) (fstT base))
    (hf : Γ ⊢[PRAAx] regularRows f t N x) (hg : Γ ⊢[PRAAx] matrix g u K N y)
    (tail : Γ ⊢[PRAAx] le (fstT base) r ⟶
      lt j L ⋏ samples (coefficients TerminalVacuumQuadraticGaussName.nameF) f t q
        N x (inst2 b j Y) P (pred (phi P)) cap (data r d A B C D) ⋏
      rows g h u v w q N K y (inst2 b j Y) P ⋏ lt i (phi P) ⋏
      le (Common.ad (entry A i) (entry B i)) r ⋏ le (Common.ad (entry C i) (entry D i)) r ⋏
      ((Common.ad (entry A i) (entry B i) ≐ r) ⋎ (Common.ad (entry C i) (entry D i) ≐ r))) :
    Γ ⊢[PRAAx] vector (nameF f g t u) address K (inputs N x y) r base (bound h v w b K Y L P d) := by
  refine vector_of_measurements (nameF f g t u) h address v w K (inputs N x y) (inst2 b j Y)
    (budget h v w b K (phi P) L Y) P d r A B C D i base hP hd class7 cut
    (GaussianNamedMatrixAction.regular f g t u N K x y hf hg) (.impI ?_)
  have witness := tail.wk.impE Prf.hyp0
  ipra_rcases witness as ⟨hj,obs,inv,rest⟩
  exact .andI (measure _ f g h t u v w q b N K x y Y L j P _ _ _ hf.wk hg.wk hj obs inv) rest

#print axioms vector_of_inverse_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticGaussMatrix
