import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityBlock
import IPRADerivations.Analysis.Names.FiniteOperations.Sums.Families.GaussianNamedFiniteSumFamilyMultiply
import IPRADerivations.Analysis.Names.FiniteOperations.Sums.Families.GaussianNamedFiniteSumFamilyCongruence

/-! Finite summation in one argument of a two-by-two determinant of Gaussian names. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityLinear

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast addF addData add_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm cross_refl cross_data_congr)
open GaussianNameRingLaws (negativeF negativeData negative_fast)
open GaussianNamedFiniteProductFamily (regularRows regular_at)
open GaussianNamedFiniteProductFamilyCongruence (equalRows)
open GaussianNamedFiniteSumFamily (nameF data regular)
open GaussianNamedFiniteSumFamilyCongruence (family_sum_cross)
open TerminalVacuumJacobiSigmaParityMinor (minorF minor)
open GaussianNamedFiniteSumFamilyAdd (family_add_cross)
open GaussianNamedFiniteSumFamilyMultiply (family_multiply_cross subst_inst1)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def linearF (f g : PR 2) := addF (multiplyF f g) (multiplyF f (negativeF g))
def linear (f g : PR 2) (a b d e : PTm n) :=
  addData (multiplyData f g a d) (multiplyData f (negativeF g) b (negativeData e))
ipra_subst linear

def body (f g : PR 2) (t u : PTm 2) (v w : PTm 1) :=
  GaussianNamedFiniteSumFamilyAdd.mixedBody
    (GaussianNamedFiniteSumFamilyMultiply.mixedBody f g t v)
    (GaussianNamedFiniteSumFamilyMultiply.mixedBody f (negativeF g) u (negativeData w))

theorem body_at (f g : PR 2) (t u : PTm 2) (v w : PTm 1) (i x : PTm n) :
    inst2 (body f g t u v w) i x =
      linear f g (inst2 t i x) (inst2 u i x) (inst1 v x) (inst1 w x) := by
  simp only [body, GaussianNamedFiniteSumFamilyAdd.inst2_mixedBody,
    GaussianNamedFiniteSumFamilyMultiply.inst2_mixedBody, linear, inst1, GaussianNameRingLaws.subst_negativeData]

theorem sum (f g : PR 2) (t u : PTm 2) (v w : PTm 1) (N x : PTm n)
    (ht : Γ ⊢[PRAAx] regularRows f t N x) (hu : Γ ⊢[PRAAx] regularRows f u N x)
    (hv : Γ ⊢[PRAAx] pointCN g (inst1 v x)) (hw : Γ ⊢[PRAAx] pointCN g (inst1 w x)) :
    Γ ⊢[PRAAx] crossEquivalent (nameF (linearF f g) (body f g t u v w))
      (addF (multiplyF (nameF f t) g) (multiplyF (nameF f u) (negativeF g)))
      (data N x) (addData (multiplyData (nameF f t) g (data N x) (inst1 v x))
        (multiplyData (nameF f u) (negativeF g) (data N x) (negativeData (inst1 w x)))) := by
  have neg : Γ ⊢[PRAAx] pointCN (negativeF g) (inst1 (negativeData w) x) := by
    simpa only [inst1,GaussianNameRingLaws.subst_negativeData] using negative_fast _ _ hw
  have l := GaussianNamedFiniteSumFamilyMultiply.mixed_regular f g t v N x ht hv
  have r := GaussianNamedFiniteSumFamilyMultiply.mixed_regular f (negativeF g) u (negativeData w) N x hu neg
  refine cross_trans _ _ _ _ _ _ (family_add_cross _ _ _ _ _ _ l r) ?_
  have p := family_multiply_cross f g t v N x ht hv
  have q := family_multiply_cross f (negativeF g) u (negativeData w) N x hu neg
  simpa only [inst1,GaussianNameRingLaws.subst_negativeData] using NameTactics.add_cross p q

theorem first (f g : PR 2) (a b c d : PTm n)
    (ha : Γ ⊢[PRAAx] pointCN f a) (hb : Γ ⊢[PRAAx] pointCN g b)
    (hc : Γ ⊢[PRAAx] pointCN f c) (hd : Γ ⊢[PRAAx] pointCN g d) :
    Γ ⊢[PRAAx] crossEquivalent (minorF f g) (linearF f g) (minor f g a b c d) (linear f g a c d b) := by
  ipra_name_ring with [ha,hb,hc,hd] using [minorF,minor,linearF,linear]

theorem second (f g : PR 2) (a b c d : PTm n)
    (ha : Γ ⊢[PRAAx] pointCN f a) (hb : Γ ⊢[PRAAx] pointCN g b)
    (hc : Γ ⊢[PRAAx] pointCN f c) (hd : Γ ⊢[PRAAx] pointCN g d) :
    Γ ⊢[PRAAx] crossEquivalent (minorF f g) (linearF g f) (minor f g a b c d) (linear g f d b a c) := by
  ipra_name_ring with [ha,hb,hc,hd] using [minorF,minor,linearF,linear]

#print axioms body_at
#print axioms sum
#print axioms first
#print axioms second

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityLinear
