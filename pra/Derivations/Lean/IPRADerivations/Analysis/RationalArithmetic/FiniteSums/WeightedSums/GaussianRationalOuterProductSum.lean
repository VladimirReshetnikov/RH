import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugationFiniteOperations

/-! Exact pair expansion of two finite Gaussian rational sums, including
a sum paired with its complex conjugate. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalOuterProductSum

open_ipra
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (rowFirst)
open GaussianRationalConjugation (point)
open GaussianRationalConjugationFiniteOperations (pointBody point_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The first row uses the first payload, and the second row the second payload. -/
def entry (f g : PTm 2) : PTm 3 :=
  qmul (inst2 f (var 0) (fstT (var 2))) (inst2 g (var 1) (sndT (var 2)))

theorem entry_at (f g : PTm 2) (i j z : PTm n) :
    inst3 (entry f g) i j z = qmul (inst2 f i (fstT z)) (inst2 g j (sndT z)) := by
  simp [entry, inst3, subst_qmul]

theorem outer_sum (f g : PTm 2) (N M x y : PTm n) :
    Γ ⊢[PRAAx] rowFirst (entry f g) N M (pairT x y) ≐ qmul (sum f N x) (sum g M y) := by
  ipra_qsum_congr
  ipra_qsum_congr
  rw [entry_at]
  ipra_rw [fst_pair, snd_pair]

/-- The squared norm as an actual two-index fold of conjugate products. -/
theorem conjugate_square (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] rowFirst (entry f (pointBody f)) N N (pairT x x) ≐
      qmul (sum f N x) (point (sum f N x)) :=
  (outer_sum f (pointBody f) N N x x).eqTrans
    (qmul_congr (.eqRefl _) (point_sum f N x).eqSymm)

#print axioms outer_sum
#print axioms conjugate_square

end LeanProofs.IPRA.Analysis.GaussianRationalOuterProductSum
