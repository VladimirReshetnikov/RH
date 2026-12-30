import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnPeak
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixGap
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedDistance
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalTraceBounds

/-! # An additive tolerance at the largest sample

The test allows twice the squared error to be as large as the
squared sample plus (B/T)². When the error agrees with the sample
on a kernel, cancellation gives a bound on the whole column. -/

set_option autoImplicit false
set_option maxHeartbeats 1120000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalColumnPeak

open_ipra

open GaussianEuclideanDistanceName (fraction fraction_represents subst_fraction)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalL1 (abs_le_of_square_bound)
open GaussianRationalMetric (bounded subst_bounded)
open RationalAlgebra (add_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE transitive)
open RationalArithmetic (add multiply subst_add subst_multiply)
open RationalDivision (multiply_rationalEq_congr)
open RationalEnergyComparison (cancel_add)
open RationalGaussianEmbedding (bounded_abs_iff embed subst_embed)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {Y W i j m k B T : PTm n}

def toleranceAt (Y W m j B T : PTm n) :=
  let p := peak Y m j
  let y := cell Y p j
  let w := cell W p j
  rationalLE (add (multiply w w) (multiply w w))
    (add (multiply y y) (fraction (B*B) (T*T)))

def tolerances (Y W m k B T : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ toleranceAt (Syn.shift Y) (Syn.shift W) (Syn.shift m)
    (var 0) (Syn.shift B) (Syn.shift T))

ipra_subst toleranceAt [subst_rationalLE,subst_add,subst_multiply,subst_cell,subst_peak,
  subst_fraction,PTm.subst_mul]
ipra_subst tolerances [Syn.shift_subst,Syn.subst_shift,subst_toleranceAt]

theorem tolerance_at (h : Γ ⊢[PRAAx] tolerances Y W m k B T) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] toleranceAt Y W m j B T := by
  ipra_elim h at j with [hj] using [tolerances,subst_toleranceAt]

theorem small_at (ht : Γ ⊢[PRAAx] le one T) (eq : Γ ⊢[PRAAx] matEq Y W m k)
    (h : Γ ⊢[PRAAx] toleranceAt Y W m j B T)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] bounded (embed (cell Y i j)) B T := by
  have e := matEq_at eq (peak_lt Y j hi) hj
  have sq := (multiply_rationalEq_congr e e).eqSymm
  have cap := cancel_add (rationalLE_congr (add_congr sq sq) (.eqRefl _) h)
  apply (bounded_abs_iff _ B ht).iffMpr
  exact abs_le_of_square_bound ht (fraction_represents B T ht)
    (fraction_represents (B*B) (T*T) (Common.one_le_mul _ _ ht ht))
    (transitive (maximal Y j hi) cap)

theorem small_of_tolerances (ht : Γ ⊢[PRAAx] le one T) (eq : Γ ⊢[PRAAx] matEq Y W m k)
    (h : Γ ⊢[PRAAx] tolerances Y W m k B T) :
    Γ ⊢[PRAAx] smallEntries Y m k B T := by
  unfold smallEntries smallRow
  ipra_enter [hi,hj] with [ht,eq,h] using [subst_matEq,subst_tolerances,
    subst_bounded,subst_embed,subst_cell]
  exact small_at ht eq (tolerance_at h hj) hi hj

#print axioms tolerance_at
#print axioms small_at
#print axioms small_of_tolerances

end LeanProofs.IPRA.Analysis.RationalColumnPeak
