import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumSegments
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Core.SumSplit

/-! Pay the reciprocal mass of an excluded interval from a containing
count. The two masks may use different data, allowing the detector data
to change at each scale. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaExcludedMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction subst_fraction fraction_order)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply subst_multiply)
open RationalFiniteSum (sum term)
open RationalNonnegativePowers (nat_mul_fraction)
open RationalSumConstants (sum_nat_codes)
open RationalSumLinearity (scaledSum scaled_term sum_homogeneous)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original integer address is also the reciprocal denominator. -/
def reciprocalBody (marks : PTm 2) : PTm 2 :=
  multiply (natCode marks) (fraction one (var 0))

/-- At a positive address the weighted row is exactly the mark divided by the address. -/
theorem row_fraction (marks : PTm 2) (i x : PTm n)
    (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] term (reciprocalBody marks) i x ≐ fraction (inst2 marks i x) i := by
  simp only [term, reciprocalBody, inst2, subst_multiply, subst_natCode, subst_fraction,
    Syn.subst_var, Matrix.cons_val_zero, PTm.subst_succ, PTm.subst_zero, one]
  exact nat_mul_fraction hi (Common.mul_one_right _)

def annulus (marks : PTm 2) (L M x : PTm n) : PTm n :=
  sum (offB (reciprocalBody marks)) M (pairT L x)

ipra_subst annulus

/-- On a positive interval contained in the counted prefix, a
pointwise domination by its mark suffices to pay the reciprocal mass. -/
theorem annulus_le (excluded detector : PTm 2) (L M x y : PTm n)
    (hL : Γ ⊢[PRAAx] le one L)
    (dominated : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      le (inst2 excluded (Syn.shift L+var 0) (Syn.shift x))
        (inst2 detector (Syn.shift L+var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] rationalLE (annulus excluded L M x) (fraction (ap2 (sumF detector) (L+M) y) L) := by
  let body := offB detector
  let c := fraction one L
  let data := pairT L y
  have bounded : Γ ⊢[PRAAx] rationalLE (annulus excluded L M x) (scaledSum (natCode body) M c data) := by
    unfold annulus scaledSum
    ipra_qsum_congr [hi] with [hL] using [c, data, subst_pairT, subst_fraction]
    let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
    let i : PTm (n+1) := var 0
    let L' := Syn.shift L
    let j := L'+i
    let x' := Syn.shift x
    let y' := Syn.shift y
    let a := inst2 excluded j x'
    let b := inst2 detector j y'
    let c' := fraction one L'
    have lower : Δ ⊢[PRAAx] le L' j := le_add_right L' i
    have hJ := le_trans hL lower
    have left := (inst2_offB_pair (Γ := Δ) (reciprocalBody excluded) i L' x').eqTrans
      (row_fraction excluded j x' hJ)
    have termAt : term (natCode body) i (pairT L' y') = natCode (inst2 body i (pairT L' y')) := by
      simp only [term, inst2, subst_natCode]
    have right := scaled_term (Γ := Δ) (natCode body) i c' (pairT L' y')
    rw [termAt] at right
    have read := (right.eqTrans (RationalAlgebra.multiply_congr (.eqRefl _)
      (GaussianRationalSyntheticBounds.natCode_congr (inst2_offB_pair detector i L' y')))).eqTrans
      ((multiply_commutative c' (natCode b)).eqTrans (nat_mul_fraction hL (Common.mul_one_right b)))
    have contained : Δ ⊢[PRAAx] le a b := Prf.impE dominated.allOpen.wk hi
    have order := fraction_order a j b L' hJ hL
      (le_trans (mul_le_mul_left L' contained)
        (le_congr (mul_comm b L') (.eqRefl _) (mul_le_mul_left b lower)))
    simpa only [term, Δ, i, L', x', y', c', data, c, Syn.shift] using
      rationalLE_congr left.eqSymm read.eqSymm order
  let C := ap2 (sumF body) M data
  let P := ap2 (sumF detector) (L+M) y
  have read := (sum_homogeneous (Γ := Γ) (natCode body) M c data).eqTrans
    ((RationalAlgebra.multiply_congr (.eqRefl c) (sum_nat_codes body M data)).eqTrans
      ((multiply_commutative c (natCode C)).eqTrans (nat_mul_fraction hL (Common.mul_one_right C))))
  have counted : Γ ⊢[PRAAx] le C P :=
    le_congr (.eqRefl C) (sum_split detector L M y).eqSymm (le_add_left _ _)
  have last := fraction_order C L P L hL hL (le_congr (mul_comm C L) (.eqRefl _) (mul_le_mul_right L counted))
  exact transitive (rationalLE_congr (.eqRefl _) read bounded) last

#print axioms annulus_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaExcludedMass
