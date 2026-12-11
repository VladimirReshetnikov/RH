import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedSpatialPeriod
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryOddSpatialFunding

/-! A fixed spatial head admits an independent choice of the later
Gaussian observations, with a uniform denominator across residues. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedSpatialFunding

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianPositiveRationalLogarithm (fraction subst_fraction)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same)
open GaussianRationalFiniteSum (multiplyBody)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open QSumTactics (qsum_read_mul_left)
open TwistThetaGaussUnitEnergy (sampleRadius)
open TwistThetaGaussianUniformCoefficientBudget (spatialError coefficient_units_positive)
open TwistThetaGaussianNormalizationPayment (spatialCost spatial_paid)
open TwistThetaNamedGaussianBilateral (subst_spatialError subst_coefficientUnits)
open TwistThetaNativeParitySign (parityBit)
open TwistThetaOrdinaryOddSpatialNamed (numeratorSquare denominatorSquare subst_numeratorSquare subst_denominatorSquare)
open TwistThetaReciprocalGaussianCoefficient (coefficientUnits)
open TwistThetaRetainedNamedPeriod (periodBody period_at periodData subst_periodData weighted_period)
open TwistThetaRetainedResidueSum (rowDistances subst_rowDistances weightedSum)
open TwistThetaRetainedSpatialFold (subst_parityBit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def parity (odd : Bool) : PTm n := if odd then one else zero

private theorem subst_parity {m : ℕ} (σ : Fin n → PTm m) (odd : Bool) :
    Syn.subst σ (parity odd) = parity odd := by cases odd <;> simp [parity, one]

def modelBody (odd : Bool) : PTm 2 :=
  if odd then multiplyBody GaussianFourierOddPeriodization.periodBody else GaussianFourierPeriodization.periodBody

def modelData (odd : Bool) (p h P K U V : PTm n) : PTm n :=
  let c := numeratorSquare h P U
  let d := denominatorSquare h V
  if odd then pairT (fraction (P*U) V) (GaussianFourierOddPeriodization.data p c d P K)
  else GaussianFourierPeriodization.data p c d P K

theorem subst_modelData {m : ℕ} (σ : Fin n → PTm m) (odd : Bool) (p h P K U V : PTm n) :
    Syn.subst σ (modelData odd p h P K U V) =
      modelData odd (Syn.subst σ p) (Syn.subst σ h) (Syn.subst σ P) (Syn.subst σ K) (Syn.subst σ U) (Syn.subst σ V) := by
  cases odd <;> simp [modelData, subst_numeratorSquare, subst_denominatorSquare, subst_fraction,
    GaussianFourierOddPeriodization.subst_data, GaussianFourierPeriodization.subst_data]

theorem at_residue (odd : Bool) (p h q P K U V z r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hK : Γ ⊢[PRAAx] le one K)
    (hV : Γ ⊢[PRAAx] le one V) (time : Γ ⊢[PRAAx] le U V) (hr : Γ ⊢[PRAAx] lt r P) :
    let N := P*K
    let E := spatialError p h q (U*N) z
    Γ ⊢[PRAAx] distanceBounded (inst2 (modelBody odd) r (modelData odd p h P K U V))
      (inst2 periodBody r (periodData P K U V (parity odd) p z)) (K*(N*E+N*E)) (coefficientUnits p h q) := by
  intro N E
  let c := numeratorSquare h P U
  let d := denominatorSquare h V
  cases odd
  · have raw := TwistThetaRetainedSpatialPeriod.even_at p h q P K U V z r hP hV hr
    have widen : Γ ⊢[PRAAx] le E (N*E) := le_congr (one_mul E) (.eqRefl _)
      (mul_le_mul_right E (Common.one_le_mul P K hP hK))
    have widenSum := mul_le_mul_left K (Common.add_le_add widen widen)
    have near := distance_radius_mono_same (coefficient_units_positive p h q) widenSum raw
    exact distance_congr (GaussianFourierPeriodization.period_at p c d P K r).eqSymm
      (period_at P K U V zero p z r).eqSymm (.eqRefl _) (.eqRefl _) near
  · have raw := TwistThetaRetainedSpatialPeriod.odd_at p h q P K U V z r hP hV time hr
    exact distance_congr (qsum_read_mul_left GaussianFourierOddPeriodization.periodBody (fraction (P*U) V) r
        (GaussianFourierOddPeriodization.data p c d P K) (GaussianFourierOddPeriodization.period_at p c d P K r)).eqSymm
      (period_at P K U V one p z r).eqSymm (.eqRefl _) (.eqRefl _) raw

def charge (P K D : PTm n) : PTm n :=
  (P*(sampleRadius*(K*((P*K)+(P*K)))))*D

def observationFloor (P K U D z : PTm n) : PTm n :=
  GaussianFastValueCut.exponent (charge P K D*spatialCost (U*(P*K)) z) zero

/-- Pay the coefficient changes once on the spatial head and sum over
all residues with the actual sampled complex character weights. -/
theorem funded (odd : Bool) (a b d c p h q K U V z D : PTm n)
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] lt b (GeneratedExponentTables.count a))
    (matchParity : Γ ⊢[PRAAx] parityBit a b ≐ parity odd)
    (hP : Γ ⊢[PRAAx] le one (a*d)) (hK : Γ ⊢[PRAAx] le one K)
    (hV : Γ ⊢[PRAAx] le one V) (time : Γ ⊢[PRAAx] le U V) (hD : Γ ⊢[PRAAx] le one D)
    (root : Γ ⊢[PRAAx] le (observationFloor (a*d) K U D z) h)
    (pi : Γ ⊢[PRAAx] le (observationFloor (a*d) K U D z) q)
    (value : Γ ⊢[PRAAx] le (observationFloor (a*d) K U D z) p) :
    let P := a*d
    Γ ⊢[PRAAx] distanceBounded (weightedSum (modelBody odd) a b d c (modelData odd p h P K U V))
      (TwistThetaRetainedSpatialPrefix.residueSum a b d c U V p z K) (num 3) D := by
  intro P
  let N := P*K
  let F := observationFloor P K U D z
  let A := U*N
  let E := spatialError p h q A z
  let budget := charge P K D
  let B := coefficientUnits p h q
  let initial := modelData odd p h P K U V
  let named := periodData P K U V (parityBit a b) p z
  have hB := coefficient_units_positive (Γ := Γ) p h q
  have rows : Γ ⊢[PRAAx] rowDistances (modelBody odd) periodBody P initial named (K*(N*E+N*E)) B := by
    unfold rowDistances
    ipra_enter [hr] with [matchParity, hP, hK, hV, time] using
      [P, N, E, A, B, initial, named, subst_parityBit, subst_parity, subst_modelData, subst_periodData,
        subst_spatialError, subst_coefficientUnits, subst_distanceBounded, subst_inst2]
    ipra_scope r sh Δ shifting [a,b,d,p,h,q,K,U,V,z]
    have point := at_residue odd p' h' q' (a'*d') K' U' V' z' r hP hK hV time hr
    have read := congrPairT (.eqRefl K') (congrPairT (.eqRefl (a'*d')) (congrPairT (.eqRefl U')
      (congrPairT (.eqRefl V') (congrPairT matchParity.eqSymm (.eqRefl (pairT p' z'))))))
    change _ ⊢[PRAAx] periodData (a'*d') K' U' V' (parity odd) p' z' ≐
      periodData (a'*d') K' U' V' (parityBit (sh a) (sh b)) p' z' at read
    exact distance_congr (.eqRefl _) (congrInst2 periodBody (.eqRefl r) read) (.eqRefl _) (.eqRefl _) point
  have raw := TwistThetaRetainedResidueSum.compare (modelBody odd) periodBody a b d c initial named
    (K*(N*E+N*E)) B ha hb hB rows
  have start : Γ ⊢[PRAAx] le (budget*spatialCost A z) (unit F) :=
    le_congr ((congrMul (.eqRefl _) (pw_zero two)).eqTrans (Common.mul_one_right _)) (.eqRefl _)
      (GaussianFastValueCut.query_budget (budget*spatialCost A z) zero)
  have rootLate : Γ ⊢[PRAAx] le h (GaussianGammaHalfSqrtPi.rootClock h) :=
    le_trans (le_succ_self h) (le_succ_self (succ h))
  have payment := spatial_paid p h q A z budget
    (le_trans start (GaussianExponentialReference.unit_monotone (le_trans root rootLate)))
    (le_trans start (GaussianExponentialReference.unit_monotone pi))
    (le_trans start (GaussianExponentialReference.unit_monotone value))
  have eq : Γ ⊢[PRAAx] (P*(sampleRadius*(K*(N*E+N*E))))*D ≐ E*budget := by
    unfold budget charge N
    ipra_ring
  have pay : Γ ⊢[PRAAx] le ((P*(sampleRadius*(K*(N*E+N*E))))*D) (num 3*B) :=
    le_congr eq.eqSymm (.eqRefl _) payment
  exact distance_congr (.eqRefl _) (weighted_period a b d c U V p z K) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ hB hD pay raw)

#print axioms funded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedSpatialFunding
