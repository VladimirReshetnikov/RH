import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimeFamilyCutoff
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.BinaryDamping
import IPRADerivations.Foundations.GeneratedModels.WeightedDamping

/-! # Damping a finite Euler product costs at most a factor of two

Let t = mD/(mD+1) and β(p) = ⌈log₂(p^D)⌉. Replace each selected
inverse factor 1−1/p by 1−t^β(p)/p. The comparison is uniform in D ≥ 1.
The two parameters are unary terms read at the same point as the prime list. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength subst_binaryLength)
open LeanProofs.IPRA.Analysis.BinaryDamping (binary_loss)
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open WeightedSelection (denominator inverseBody inverse_product_le)

variable (g : PTm 2) (m a : PTm 1)

def scale : PTm 2 :=
  let d := inst1 a (var 1)
  pw (succ (inst1 m (var 1) * d)) (binaryLength (pw g d))

def removed : PTm 2 :=
  let d := inst1 a (var 1)
  monus (scale g m a) (pw (inst1 m (var 1) * d) (binaryLength (pw g d)))

theorem removed_le {n : ℕ} {Γ : List (Fm PTm n)} (i z : PTm n) (ha : Γ ⊢[PRAAx] le one (inst1 a z)) :
    Γ ⊢[PRAAx] le (inst1 m z * inst2 (removed g m a) i z)
      (inst2 (scale g m a) i z * binaryLength (inst2 g i z)) := by
  simp only [removed,scale,inst2,pw,PTm.subst_monus,subst_ap2,PTm.subst_succ,
    PTm.subst_mul,subst_inst1,Syn.subst_var,Matrix.cons_val_one,subst_binaryLength]
  exact binary_loss _ _ ha

variable {g} {M : PRAModel} {x : M.V} {U : PTm 2} {N z X r L : PTm 1}

/-- The common denominator of the two products is the original
weight numerator times the product of the scales. -/
theorem Family.damped (F : PTm 2) (h : Family M x U g N z z X r)
    (ha : le one (inst1 a z) ∈ theory M x)
    (pos : le one (X * inst1 m z) ∈ theory M x)
    (size : le X (pw two L) ∈ theory M x) (width : le (num 12*r*L) (inst1 m z) ∈ theory M x) :
    le (ap2 (prodF (inverseBody U F (scale g m a) (removed g m a))) N z)
      (two * (denominator U N z * ap2 (prodF (scale g m a)) N z)) ∈ theory M x := by
  refine inverse_product_le U F _ _ _ (fun i => binaryLength (inst2 g i z))
    pos (h.budget size width) (fun _ hi => h.cost F hi) ?_
  exact fun i _ => ipra_fact [ha] => removed_le g m a i z ha

#print axioms removed_le
#print axioms Family.damped

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
