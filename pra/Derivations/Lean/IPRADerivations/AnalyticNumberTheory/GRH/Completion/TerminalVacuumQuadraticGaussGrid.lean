import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticGaussMatrix
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.GaussianCyclotomicVector
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianQuadraticBoxTable

/-! # Quadratic Gauss vectors indexed by a signed box shell

A supported word supplies all the coefficients and a slot attaining the
shell radius. The evaluation vector is ordered by slot and primitive
phase. A fixed left inverse suffices for all radii and all words. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticGaussGrid

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_positive)
open LeanProofs.IPRA.Combinatorics.SignedBoxGrid (block offset bounded selected)
open LeanProofs.IPRA.Combinatorics.SignedBoxShell (size word witness subst_word)
open GaussianCyclotomicVector (pack rowKey index key samples_at inverse_rows subst_pack)
open GaussianEnergyShell (vector threshold)
open GaussianNamedCyclotomicMeasure (valueF)
open GaussianNamedLeftInverse (inverse)
open GaussianNamedMatrixAction (matrix address inputs subst_inputs)
open GaussianNamedQuadraticPolynomial (coefficients)
open GaussianNamedQuadraticTable (slot slot_at)
open GaussianQuadraticBoxTable (rows subst_rows)
open TerminalVacuumQuadraticGaussMatrix (bound vector_of_inverse_rows)
open TerminalVacuumQuadraticGaussName (nameF point_name)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def observations := valueF (coefficients nameF)
def readAt := GaussianCyclotomicVector.address (coefficients nameF) slot
def change (g : PR 2) (u : PTm 2) := GaussianNamedLinearForm.nameF observations g readAt u
def limit (h : PR 2) (v : PTm 2) (K L P d z : PTm n) :=
  bound h v rowKey key K (pairT (phi P) z) L P d

def datum (L P d y r w : PTm n) :=
  inputs (L*phi P) (pack P (pred (phi P)) (rows L (phi P) r w d)) y

ipra_subst datum [subst_inputs,subst_pack,subst_rows,phi,subst_ap2,PTm.subst_pred]

theorem limit_positive (h : PR 2) (v : PTm 2) (K L P d z : PTm n) :
    Γ ⊢[PRAAx] le one (limit h v K L P d z) :=
  Common.one_le_two_mul _ (Common.one_le_succ _)

theorem shell_vector (E : PTm 3) (g h : PR 2) (u v : PTm 2)
    (K L P d y z r p t base : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (hg : Γ ⊢[PRAAx] matrix g u K (L*phi P) y) (hh : Γ ⊢[PRAAx] matrix h v (L*phi P) K z)
    (inv : Γ ⊢[PRAAx] inverse g h u v K (L*phi P) y z)
    (cut : Γ ⊢[PRAAx] le (threshold (GaussianOrderedTimeShell.rank base)
      (limit h v K L P d z)) (fstT base))
    (ht : Γ ⊢[PRAAx] lt t (size E (L*phi P) r p)) :
    Γ ⊢[PRAAx] vector (change g u) address K
      (datum L P d y r (word E (L*phi P) r p t)) r base (limit h v K L P d z) := by
  let m := phi P
  let w := word E (L*m) r p t
  let k := witness (L*m) r w
  let j := quo k m
  let i := rem k m
  let A := block L m r w zero
  let B := offset L m r
  let C := block L m r w (L*m)
  let a := coefficients nameF
  let x := rows L m r w d
  have hm := phi_positive hP
  have pick := selected E L m r p t hm ht
  ipra_rcases pick as ⟨hj,hi,top⟩
  have hf := GaussianCyclotomicVector.regular a slot L P (pred m) x hP
    (GaussianQuadraticBoxTable.regular nameF L m r w d hm
      (point_name d (le_trans Common.one_le_two hd.andE₁)))
  have obs := samples_at a slot L P (pred m) x j _ z hf hj (slot_at j r d A B C B)
  have recover := inverse_rows g h u v L P K j y z hh inv hj
  have ha := bounded L m r w zero j i hj hi
  have hc := bounded L m r w (L*m) j i hj hi
  exact vector_of_inverse_rows observations g h readAt u v rowKey index key (L*m) K
    (pack P (pred m) x) y (pairT m z) L j P d r (Foundations.MasterCertificate.entry A j)
    (Foundations.MasterCertificate.entry B j) (Foundations.MasterCertificate.entry C j)
    (Foundations.MasterCertificate.entry B j) i base hP hd class7 cut hf hg
    (.impI (.andI hj.wk (.andI obs.wk (.andI recover.wk (.andI hi.wk
      (.andI ha.wk (.andI hc.wk top.wk)))))))

#print axioms limit_positive
#print axioms shell_vector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticGaussGrid
