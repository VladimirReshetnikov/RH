import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeJointWalk
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedRational

/-! Read the generator powers in the sample basis. Multiplying a residual
row by the corresponding dual column gives the one-step error. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalIntegerNormalization (normalize positive_form)
open RationalArgmin (denominator_positive)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric
  distance_radius_mono distance_radius_mono_same distance_radius_mono_den)
open GaussianRationalFiberVandermonde (W W_lookup weight_upper)
open GaussianRationalHorner (qmul)
open GaussianRationalReciprocal (power power_succ power_zero qone)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData scalar_body_at)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadCodedMatrixAlgebra (matId matId_at rightMap_id_right rightMap_canonical)
open SpreadMatrixTrace (same read chain flip pre post assoc trace_eq cyclic tr diagonal diagonal_at)
open TerminalLatticePolynomial (inversePair subst_inversePair)
open TerminalIndexedMatrix (mul lift subst_lift subst_mul)
open TerminalIndexedCompanion (unit)
open RationalGaussianEmbedding (embed)

open GaussianRationalFiniteSum (sum_multiply)
open GaussianReciprocalHorner (qmul_associative)
open private term from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorResidual

def dualPower (X R m j : PTm n) := mul (lift (orbit X m j) m) R m
def spectral (B X R m j : PTm n) := mul (W B m) (dualPower X R m j) m
def colBound (Z m i S : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  bounded (cell (Syn.shift Z) (var 0) (Syn.shift i)) (Syn.shift S) one)

ipra_subst dualPower [subst_mul,subst_lift]
ipra_subst spectral [subst_mul]
ipra_subst colBound [Syn.shift_subst,Syn.subst_shift]

theorem spectral_start (B X R m i : PTm n)
    (e : Γ ⊢[PRAAx] inversePair R (W B m) m m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (spectral B X R m zero) i i ≐ qone := by
  have z : Γ ⊢[PRAAx] orbit X m zero ≐ unit m := TerminalIndexedLattice.start _ _ _
  unfold spectral dualPower
  ipra_rw [z] using [subst_mul,subst_lift]
  have a := chain (post R m (TerminalLatticeJoint.lift_unit (Γ := Γ) m))
    (flip (TerminalLatticePolynomial.identity R m m))
  have b := chain (pre (W B m) m a) (chain (flip (assoc _ _ _ _ _ _ _))
    (chain (rightMap_id_right _ _ _ (rightMap_canonical _ _ _ _ _)) e.andE₂))
  exact (read b hi hi).eqTrans ((matId_at _ _ _ hi hi).eqTrans
    (GaussianRationalLagrangeCardinals.delta_equal _ _ (.eqRefl _)))

theorem applied_col (B X Z m i y S D : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] defect B X m i y D) (b : Γ ⊢[PRAAx] colBound Z m i S) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul y (scalarDot (W B m) Z m i i))
      (scalarDot (mul (W B m) (lift X m) m) Z m i i) (m*S) D := by
  unfold scalarDot
  refine distance_congr (sum_multiply scalarBody _ _ _) (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_
  ipra_qsum_dist S D [hj] with [hd,e,b] using [subst_lift,subst_mul]
  ipra_scope j sh Δ shifting [B,X,Z,m,i,y]
  ipra_specialize e at j as r with [hj] using [defect,subst_lift,subst_mul]
  ipra_specialize b at j as t with [hj] using [colBound]
  have a := (qmul_congr (.eqRefl y') (scalar_body_at (Γ := Δ) (W B' m') Z' i' i' j)).eqTrans
    (qmul_associative _ _ _).eqSymm
  exact distance_congr a.eqSymm (scalar_body_at _ _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (term _ _ _ _ _ hd r t)

theorem spectral_step (B X R m i j y S D : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hd : Γ ⊢[PRAAx] le one D) (e : Γ ⊢[PRAAx] defect B X m i y D)
    (b : Γ ⊢[PRAAx] colBound (dualPower X R m j) m i S) :
    Γ ⊢[PRAAx] distanceBounded (cell (spectral B X R m (succ j)) i i)
      (qmul y (cell (spectral B X R m j) i i)) (m*S) D := by
  have f := chain (flip (assoc (Γ := Γ) (lift X m) (lift (orbit X m j) m) R m m m m))
    (post R m (TerminalLatticeSpan.next X (unit m) m j))
  have u := read (chain (assoc _ _ _ _ _ _ _) (pre (W B m) m f)) hi hi
  have v := (right_map_cell (W B m) (dualPower X R m j) m m m i i hi hi).eqSymm
  exact distance_symmetric _ _ _ _ hd
    (distance_congr (qmul_congr (.eqRefl _) v) ((right_map_cell _ _ _ _ _ _ _ hi hi).eqSymm.eqTrans u)
      (.eqRefl _) (.eqRefl _) (applied_col _ _ _ _ _ _ _ _ hd e b))

#print axioms spectral_start
#print axioms spectral_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
