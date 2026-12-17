import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFiniteSum
import IPRADerivations.Core.EvalTactics

/-! # Convolution of two rational families

For a coded group with inverse translations p, the coefficient of g
is the sum of c(i) d(i⁻¹ g) over the common enumeration. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open RationalArithmetic (multiply subst_multiply)
open RationalFiniteSum (sum subst_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def convolutionData (N u w z : PTm n) := pairT (pairT N u) (pairT w z)

ipra_subst convolutionData

def convolutionTerm (p c d : PTm 2) : PTm 2 :=
  let g := fstT (var 1)
  let u := fstT (sndT (var 1))
  let wz := sndT (sndT (var 1))
  multiply (inst2 c (var 0) (fstT wz)) (inst2 d (inst2 p g (pairT (var 0) u)) (sndT wz))

def convolution (p c d : PTm 2) : PTm 2 :=
  let Nu := fstT (var 1)
  sum (convolutionTerm p c d) (fstT Nu) (pairT (var 0) (pairT (sndT Nu) (sndT (var 1))))

theorem convolutionTerm_at (p c d : PTm 2) (i g u w z : PTm n) :
    Γ ⊢[PRAAx] inst2 (convolutionTerm p c d) i (pairT g (pairT u (pairT w z))) ≐
      multiply (inst2 c i w) (inst2 d (inst2 p g (pairT i u)) z) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT g (pairT u (pairT w z))] (convolutionTerm p c d) ≐ _
  simp only [convolutionTerm,subst_multiply,subst_inst2,subst_fstT,subst_sndT,subst_pairT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_multiply,subst_inst2,subst_pairT]

theorem convolution_at (p c d : PTm 2) (g N u w z : PTm n) :
    Γ ⊢[PRAAx] inst2 (convolution p c d) g (convolutionData N u w z) ≐
      sum (convolutionTerm p c d) N (pairT g (pairT u (pairT w z))) := by
  ipra_eval [convolution,convolutionData,subst_sum]

#print axioms convolution_at
#print axioms convolutionTerm_at

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
