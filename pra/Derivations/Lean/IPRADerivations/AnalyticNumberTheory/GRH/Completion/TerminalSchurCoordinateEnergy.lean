import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurConjugateScale
import IPRADerivations.Analysis.Geometry.Distances.GaussianEuclideanDistanceName
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingCoordinates
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFiniteCauchySchwarz
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedCommonDenominator

/-! # The permuted signed grid as a family of square matrices

The permutation acts on the entire coordinate sequence, before splitting
it into the matrices at the individual places. The common denominator
then gives an exact rational energy identity for the full family. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurCoordinateEnergy

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ComplexLogarithmRemainder (normSq)
open GaussianEuclideanDistanceName (fraction subst_fraction fraction_order)
open GaussianFillingAction (familyEnergy coordinateCount coordinateIndex coordinateMatrices
  subst_coordinateMatrices matrices_read read_coordinate coordinate_energy)
open GaussianFiniteSumSquaredNorm (normBody norm_term)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (subst_qnormSq)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalArithmetic (represents subst_represents)
open RationalFiniteSum (sum_well_formed)
open RationalSignedCommonDenominator (represented_normalize)
open TerminalFillingProductAction (dimension)
open TerminalSchurConjugateScale (scaledPoint scaledSquareBody squared_point squared_code subst_scaledCode)
open TerminalSchurGaussianSignedNodes (step subst_step denominator subst_denominator axisSquareBody)
open private sum_represents from
  IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFiniteCauchySchwarz
open private scaled_square_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurConjugateScale

variable {n : ℕ} {Γ : List (Fm PTm n)} {L M p i j v B E z : PTm n}

def data (v B E z : PTm n) := pairT (pairT v z) (pairT B E)

def scaledGrid (σ : PTm 2) : PTm 2 :=
  let t := fstT (var 1)
  let d := sndT (var 1)
  scaledPoint (fstT t) (fstT d) (inst2 σ (var 0) t) (sndT d) (sndT t)

def matrices (perm : PTm 2) (L M v B E z : PTm n) :=
  coordinateMatrices (scaledGrid perm) L M (data v B E z)

def squareDen (B E z : PTm n) := (B * denominator E z) * (B * denominator E z)

ipra_subst data
ipra_subst matrices
ipra_subst squareDen
ipra_subst scaledPoint [GaussianRationalHorner.subst_ofGaussian,subst_scaledCode,subst_denominator]

theorem scaledGrid_at (σ : PTm 2) (v B E z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaledGrid σ) i (data v B E z) ≐
      scaledPoint v B (inst2 σ i (pairT v z)) E z := by
  unfold data
  ipra_eval! [scaledGrid,subst_scaledPoint,subst_inst2]

theorem matrix_cell (σ : PTm 2) (v B E z : PTm n) (hp : Γ ⊢[PRAAx] lt p M)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry L p))) (hj : Γ ⊢[PRAAx] lt j (dimension (entry L p))) :
    Γ ⊢[PRAAx] cell (entry (matrices σ L M v B E z) p) i j ≐
      scaledPoint v B (inst2 σ (coordinateIndex L p i j) (pairT v z)) E z :=
  (read_coordinate (matrices_read _ _ _ _) hp hi hj).eqTrans (scaledGrid_at _ _ _ _ _ _)

theorem squareDen_positive (hB : Γ ⊢[PRAAx] le one B) (hE : Γ ⊢[PRAAx] le one E)
    (hz : Γ ⊢[PRAAx] le one (step z)) :
    Γ ⊢[PRAAx] le one (squareDen B E z) := by
  have hd : Γ ⊢[PRAAx] le one (B * denominator E z) := Common.one_le_mul _ _ hB (Common.one_le_mul _ _ hE hz)
  exact Common.one_le_mul _ _ hd hd

private theorem square_at (σ : PTm 2) (v i : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hE : Γ ⊢[PRAAx] le one E) (hz : Γ ⊢[PRAAx] le one (step z)) :
    Γ ⊢[PRAAx] represents (inst2 (normBody (scaledGrid σ)) i (data v B E z))
      (ZT.ofNat (inst2 (scaledSquareBody σ) i (pairT v z))) (squareDen B E z) := by
  change Γ ⊢[PRAAx] represents (RationalFiniteSum.term (normBody (scaledGrid σ)) i (data v B E z)) _ _
  rw [norm_term]
  ipra_rw [scaledGrid_at σ v B E z i,scaled_square_at σ v z i,
    squared_code v (inst2 σ i (pairT v z)) z hz] using [subst_represents,ZT.subst_ofNat,subst_qnormSq]
  exact squared_point _ _ _ _ _ hB hE hz

theorem energy_fraction (σ : PTm 2) (L M v : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hE : Γ ⊢[PRAAx] le one E) (hz : Γ ⊢[PRAAx] le one (step z)) :
    Γ ⊢[PRAAx] familyEnergy L (matrices σ L M v B E z) M ≐
      fraction (ap2 (sumF (scaledSquareBody σ)) (coordinateCount L M) (pairT v z)) (squareDen B E z) := by
  have hd := squareDen_positive hB hE hz
  refine (coordinate_energy _ _ _ _).eqTrans (represented_normalize _ _ _ hd
    (sum_well_formed _ _ _) (sum_represents _ _ _ _ _ _ hd ?_))
  ipra_enter [_hi] with [hB,hE,hz] using [subst_step,subst_data,subst_squareDen,one]
  exact square_at _ _ _ hB hE hz

theorem total_bounded (σ τ : PTm 2) (L M v : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hE : Γ ⊢[PRAAx] le one E) (hz : Γ ⊢[PRAAx] le one (step z))
    (inverse : Γ ⊢[PRAAx] Permutation.invAll σ τ (coordinateCount L M) (pairT v z)) :
    Γ ⊢[PRAAx] familyEnergy L (matrices σ L M v B E z) M ≐
      fraction (normSq v * ap2 (sumF axisSquareBody) (two * coordinateCount L M) z) (squareDen B E z) := by
  refine (energy_fraction σ L M v hB hE hz).eqTrans ?_
  ipra_rw [TerminalSchurConjugateScale.total σ τ v z _ hz inverse] using [subst_fraction]

theorem radius_guard_bounded (σ τ : PTm 2) (L M v T S : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hE : Γ ⊢[PRAAx] le one E) (hz : Γ ⊢[PRAAx] le one (step z)) (hs : Γ ⊢[PRAAx] le one S)
    (inverse : Γ ⊢[PRAAx] Permutation.invAll σ τ (coordinateCount L M) (pairT v z))
    (scalar : Γ ⊢[PRAAx] le (normSq v*S) (T*(B*B))) :
    let R := ap2 (sumF axisSquareBody) (two * coordinateCount L M) z
    let D := denominator E z
    Γ ⊢[PRAAx] rationalLE (familyEnergy L (matrices σ L M v B E z) M) (fraction (T*R) (S*(D*D))) := by
  intro R D
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _ hE hz
  have h := TerminalSchurConjugateScale.radius_guard σ τ v z _ B T S hz inverse scalar
  ipra_rw [energy_fraction σ L M v hB hE hz] using [subst_rationalLE]
  refine fraction_order _ _ _ _ (squareDen_positive hB hE hz)
    (Common.one_le_mul _ _ hs (Common.one_le_mul _ _ hD hD)) ?_
  unfold squareDen
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (D*D) h)

#print axioms subst_data
#print axioms subst_matrices
#print axioms subst_squareDen
#print axioms subst_scaledPoint
#print axioms scaledGrid_at
#print axioms matrix_cell
#print axioms squareDen_positive
#print axioms energy_fraction
#print axioms total_bounded
#print axioms radius_guard_bounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurCoordinateEnergy
