import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianKernelComparison
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugationFiniteOperations
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.SpecializeTactic

/-! # Conjugating a finite weighted sum over two indices

In the reflected weights the multiplier and the original weight
are multiplied before conjugation. This ensures canonicality even
when the weight was supplied in a noncanonical representation. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra

open_ipra

open GaussianRationalConjugation (point subst_point point_congr point_mul point_involution_canonical)
open GaussianRationalConjugationFiniteOperations (point_sum point_body_at)
open GaussianRationalHorner (qmul subst_qmul qmul_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reflect_term {s p u : PTm n} (w : PTm n) (e : Γ ⊢[PRAAx] s ≐ qmul p (point u)) :
    Γ ⊢[PRAAx] qmul s w ≐ point (qmul u (point (qmul p w))) := by
  have a := e.eqTrans (qmul_commutative p (point u))
  have b := point_involution_canonical (qmul p w) (GaussianRationalHorner.qmul_canonical (Γ := Γ) p w)
  exact (qmul_congr a (.eqRefl w)).eqTrans ((qmul_associative _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) b.eqSymm).eqTrans (point_mul _ _).eqSymm))

def reflectsAt (S p U : PTm 2) (M y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶
    inst2 S (var 0) (Syn.shift y) ≐
      qmul (inst2 p (var 0) (Syn.shift y)) (point (inst2 U (var 0) (Syn.shift y))))

def reflects (S p U t : PTm 2) (N M x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    reflectsAt S p U (Syn.shift M) (inst2 t (var 0) (Syn.shift x)))

ipra_subst reflectsAt [Syn.subst_shift,Syn.shift_subst]
ipra_subst reflects [Syn.subst_shift,Syn.shift_subst]

theorem reflect_kernel {S p U t : PTm 2} {N M x : PTm n} (W : PTm 2)
    (h : Γ ⊢[PRAAx] reflects S p U t N M x) :
    Γ ⊢[PRAAx] kernelSum S W t N M x ≐
      point (kernelSum U (point (qmul p W)) t N M x) := by
  refine Prf.eqTrans ?_ (point_sum (kernelBody U (point (qmul p W)) t) N (pairT M x)).eqSymm
  ipra_qsum_congr [hj] using [kernelSum]
  rw [point_body_at]
  refine (kernelBody_at S W t (Syn.shift M) (var 0) (Syn.shift x)).eqTrans ?_
  refine Prf.eqTrans ?_ ((point_congr (kernelBody_at U (point (qmul p W)) t
    (Syn.shift M) (var 0) (Syn.shift x))).eqTrans (point_sum _ _ _)).eqSymm
  have row := h.allOpen.wk.impE hj
  ipra_qsum_congr [hi] with [row] using [subst_inst2,subst_reflectsAt]
  rw [point_body_at]
  simp only [inst2,subst_qmul,subst_point]
  ipra_specialize row at (var 0) as e with [hi] using [reflectsAt,subst_inst2]
  exact reflect_term _ e

#print axioms reflect_term
#print axioms reflect_kernel

end LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra
